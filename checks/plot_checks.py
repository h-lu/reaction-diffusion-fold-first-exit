"""Independently read back the plotted data. No generator or solver imports.

Check the accepted-step records and CSV, then recover vector coordinates
from TikZ. Reconstruct the field samples by a Chebyshev recurrence, including
image orientation and quantization. Decode the actual PDF image streams.
Run after field_plots.py --check --export. If present, the article PDF
must have the same six inline images as the separate figure.
"""
from pathlib import Path
import json
import re
import zlib

import numpy as np
from pypdf import PdfReader

BASE = Path(__file__).resolve().parents[1]
OUT, BUILD = BASE/"output", BASE/"build"
D = dict(np.load(OUT/"fields.npz", allow_pickle=False))
S = json.loads((OUT/"fields.json").read_text())
T, H, E = S["reduced_contact"], S["actual_height_zero"], S["event"]
RESULT = {}


def need(cond, message):
    if not cond:
        raise ValueError(message)


def check(x, y, name, tol=5.01e-7):
    x, y = np.asarray(x), np.asarray(y)
    need(x.shape == y.shape, (name, x.shape, y.shape))
    error = float(np.max(np.abs(x-y)))
    need(error <= tol, (name,error,tol))
    return error


def values(c, x):
    # e_j(x*pi) = sqrt(2) T_j(-sin(pi*x)) for j>0.
    a = np.moveaxis(c, -1, 0).copy()
    a[1:] *= np.sqrt(2.)
    return np.polynomial.chebyshev.chebval(-np.sin(np.pi*x), a)


def verify_data():
    check(D["ranks"], [1,2,3,4,5,6,7,8,12,16,24,32], "Ranks", 0.)
    check(D["w"], [.04,-.023,.006], "Entrance", 0.)
    check(D["stage_theta"], [0,.02,T-.0016,T,H,.04,E], "Stages", 1e-16)
    check(D["x_pi"], np.linspace(-419/840,419/840,420), "Space", 2e-16)
    count, drift = 0, 0.
    runs = np.load(OUT/"field-runs.npz", allow_pickle=False)
    coeff = np.zeros((12,2,32))
    times = []
    for i,n in enumerate(D["ranks"]):
        a = runs[f"rank_{n}"]
        need(a.shape == (S["cases"][i]["steps"]+1,2+2*n)
             and np.all(np.isfinite(a)) and np.all(np.diff(a[:,0])>0), "Raw trajectory")
        count += len(a)
        check(a[:,0]*8e-6+T, a[:,1], "Time conversion", 3e-17)
        drift = max(drift,check(.04-a[:,1], a[:,n+2], "Clock", 3e-17))
        actual = a[:,2:].reshape(-1,2,n)
        ini = np.zeros((2,32))
        ini[0,:12], ini[1,:3] = D["u_i"], D["w"]
        check(actual[0], ini[:,:n], "Initial projection", 1e-16)
        check(actual[0], D[f"initial_{n}"], "Stored start", 1e-16)
        need(max(actual[:-1,0,0]) < .12 and abs(actual[-1,0,0]-.12)<5e-14,
             "First hit at stored steps")
        coeff[i,:,:n] = actual[-1]
        times.append(a[-1,1])
    check(coeff, D["exit_coeff"], "Hits", 2e-17)
    check(times, D["theta_e"], "Times", 1e-16)
    gap = coeff-coeff[10]
    dist = np.sqrt(np.einsum("ijk,k->ij",gap**2,1+np.arange(32)**2))
    clock = np.asarray(times)-times[10]
    check(dist, D["field_errors"], "H1 errors", 1e-16)
    check(clock, D["time_error_signed"], "Signed differences", 1e-16)
    table = np.loadtxt(OUT/"exit-errors.csv",delimiter=",",skiprows=1)
    check(table, np.c_[D["ranks"],times,clock,dist], "Rank CSV", 1e-16)
    x = D["profile_x_pi"]
    check(x, np.linspace(-.5,.5,121), "Profile points", 1e-16)
    field = values(D["stage_coeff"],x)
    check(field, D["stage_fields"], "Stage profiles", 3e-16)
    slices = np.loadtxt(OUT/"slices.csv",delimiter=",",skiprows=1).reshape(7,121,8)
    for j,t in enumerate(D["stage_theta"]):
        a,b = D["stage_coeff"][j,:,0]
        q = np.ones_like(x)
        want = np.c_[t*q,t/8e-6*q,x*np.pi,x,field[j].T,a*q,b*q]
        check(slices[j], want, "Spatial CSV", 2e-12)
    check(D["stage_coeff"][0,0,:12],D["u_i"],"Profile at entry",2e-16)
    check(D["stage_coeff"][-1],coeff[10,:,:24],"Profile at exit",2e-14)
    check(D["mode_coeff"][0],D["stage_coeff"][0],"First mode sample",1e-16)
    check(D["mode_coeff"][-1],D["stage_coeff"][-1],"Last mode sample",1e-16)
    check(values(gap[2],x), D["exit_gap_n3"], "Exit profiles", 2e-16)
    need(D["u_zero"][0,1]<T<D["u_zero"][-1,1] and T<H<.04<E,
         "Sign changes and stages")
    need(abs((E-T)/8e-6-108.1)<.05 and abs(E-T-.000865)<5e-7,"Two delay scales")
    cu = D["u_i"].copy()
    cu[0] -= S["hom_u"]
    cv = D["w"].copy()
    cv[0] -= .04
    entry = [np.sqrt(np.sum((1+np.arange(a.size)**2)*a**2)) for a in (cu,cv)]
    check(entry,[.02475,.03519],"Entrance radii",5e-6)
    first = np.abs(D["stage_coeff"][[3,6],:,1])
    need(abs(first[1,1]-first[0,1])<2e-5 and
         np.allclose(first[:,0],[.0210,.0282],rtol=0,atol=5e-5), "Mode text")
    need(D["stage_coeff"][0,1,3]==0 and abs(D["stage_coeff"][3,1,3])>5e-5,
         "Generated coefficient")
    need(np.all(field[5,:,0]*field[5,:,-1]<0)
         and np.all(field[6,0]>0), "Endpoint signs")
    check(field[6,0,[0,-1]],[.1583,.0786],"Introductory example",5e-5)
    check([D["H_equilibrium"][0],D["stage_coeff"][4,0,0]],[-.00148,-.01615],
          "Frozen and moving means",5e-6)
    check(dist[2,1],1.87e-4,"Rank three norm",5.e-7)
    need(abs(clock[2]-6.54e-9)<5.e-12 and abs((H-T)-1.60e-8)<5e-11
         and abs(E-.0403980070)<5e-11 and abs(T-.0395333540)<5e-11,
         "Rounded timing differences")
    RESULT["raw"] = dict(ranks=12,rows=count,clock_drift=drift,spatial_csv_rows=slices.size//8,
                         ranks_csv_rows=len(table),mode1_at_contact_and_hit=first.tolist(),
                         first_last_u_zero_time=D["u_zero"][[0,-1],1].tolist())
    return field, gap, dist, clock


def coords(text):
    return np.array(re.findall(r"\(([-.\d]+),([-.\d]+)\)",text),float)


def drawing(name, expected):
    src = (BASE/"figures"/(name+".tikz")).read_text()
    parts = re.findall(r"plot coordinates \{(.*?)\};", src, re.S)
    errors = [check(coords(a),b,name) for a,b in zip(parts,expected,strict=True)]
    RESULT[name] = dict(paths=len(expected),points=sum(map(len,expected)),
                        max_coordinate_error_cm=max(errors))
    return src


def streams(path):
    pattern = rb"BI /W (\d+) /H (\d+) /CS /RGB /BPC 8 /I false /F \[/AHx /Fl\] ID\s*([0-9a-f\s]+)>\s*EI Q"
    images = []
    for page in PdfReader(path).pages:
        content = page.get_contents().get_data()
        for w,h,b in re.findall(pattern, content):
            raw = zlib.decompress(bytes.fromhex(b.decode("ascii")))
            images.append(np.frombuffer(raw,np.uint8).reshape(int(h),int(w),3))
    need(len(images)==6, "Inline RGB in "+path.name)
    return images


def colour_table():
    stops = np.array([[27,31,79],[41,69,127],[29,107,149],[17,144,146],
                      [71,177,132],[164,207,111],[253,235,134]])
    i,r = np.divmod(np.arange(256)*6,255)
    return ((stops[i]*(255-r[:,None])+stops[np.minimum(6,i+1)]*r[:,None]+127)//255).astype(np.uint8)


def heatmaps():
    imgs = streams(BUILD/"artwork"/"fields.pdf")
    if (BASE/"first-exit.pdf").is_file():
        for a,b in zip(imgs,streams(BASE/"first-exit.pdf"),strict=True):
            need(np.array_equal(a,b), "Article image stream")
        RESULT["article_streams_checked"] = True
    palette = colour_table()
    wanted = []
    arrays = dict(x_pi=D["x_pi"])
    pixels = 0
    for j,(prefix,x,t0,n) in enumerate([("full",0,0,1440),("zoom",6.12,T-.001,960)]):
        tt = t0+(E-t0)*(np.arange(n)+.5)/n
        check(D[prefix+"_theta"],tt,"Time grid",1e-16)
        aa = values(D[prefix+"_coeff"],D["x_pi"])
        arrays[prefix+"_theta"] = tt
        arrays[prefix+"_values"] = aa
        for k,(name,y,lo,hi) in enumerate([("u",3.45,-.26,.18),("v",0,-.03,.09)]):
            plane = aa[:,k].T[::-1]
            need(plane.min()>=lo and plane.max()<=hi, "Colour limits")
            index = np.rint((plane-lo)*255/(hi-lo)).astype(int)
            pixels += index.size
            need(np.array_equal(palette[index],imgs[2*j+k]),"Quantized field or orientation")
            xs,times = D[name+"_zero"+("_zoom" if j else "")].T
            wanted.append(np.c_[x+(times-t0)*5.49/(E-t0),y+(xs+.5)*2.85])
    for bar in imgs[4:]:
        need(bar.shape==(512,32,3) and np.all(bar == palette[255-np.arange(512)//2,None]),
             "Colour bar")
    source = drawing("fields",wanted)
    for s in ("u<0","u>0","v<0","v>0"):
        need(source.count("$"+s+"$")==1,s)
    dashed = [coords(s) for s in source.splitlines() if "dashed,line width=.7pt" in s]
    tx = 6.12+5.49*.001/(E-T+.001)
    check(dashed,[[[tx,3.45],[tx,6.3]],[[tx,0],[tx,2.85]]],"Reduced contact lines")
    RESULT["fields"].update(exact_pixels=pixels,bar_pixels=2*512*32,contact_abscissa_cm=tx)
    np.savez_compressed(BUILD/"raw-grid.npz",**arrays)


def modes():
    t = D["mode_theta"]
    paths = []
    for j,m,lo,height in [(1,1e3,16,14),(2,1e3,0,6.5),(3,1e6,-4,69)]:
        for test,x in [(t<=T,6.58*t/T),(t>=T,7.1+4.65*(t-T)/(E-T))]:
            for k in range(2):
                a = np.abs(D["mode_coeff"][test,k,j])
                paths.append(np.c_[x[test],(3-j)*2.35+2*(m*a-lo)/height])
    drawing("amplitudes",paths)


def profiles(field):
    x = D["profile_x_pi"]
    paths,means = [],[]
    for i,left,lo,span in [(0,0,-.27,.45),(1,7.25,-.03,.12)]:
        for j in [0,1,6]:
            paths.append(np.c_[left+(x+.5)*5.56,4.68+3.4*(field[j,i]-lo)/span])
            m = 4.68+3.4*(D["stage_coeff"][j,i,0]-lo)/span
            means.append([[left,m],[left+5.56,m]])
    for y in [field[2,0],field[4,0],values(D["H_equilibrium"],x)]:
        paths.append(np.c_[(x+.5)*5.56,3.4*(y+.08)/.125])
    for y in field[5]:
        paths.append(np.c_[7.25+(x+.5)*5.56,3.4*(y+.044)/.088])
    src = drawing("profiles",paths)
    check([coords(s) for s in src.splitlines() if "draw[still]" in s][:6],means,"Means")
    check(np.vstack([coords(s) for s in src.splitlines() if "circle (.045cm)" in s]),
          paths[8][::10],"Frozen markers")


def ranks(gap,dist,clock):
    x = D["profile_x_pi"]
    paths = [np.c_[.9+10.92*(x+.5),-4.81+2.76*(v*1.e5+10.6)/21.2]
             for v in values(gap[2],x)]
    src = drawing("resolution",paths)
    a = np.vstack([coords(s) for s in src.splitlines() if "fill[forest]" in s])
    b = np.vstack([coords(s) for s in src.splitlines() if "fill[ocean]" in s])[:7]
    c = np.array([coords(s).mean(axis=0) for s in src.splitlines() if "draw[rust," in s])[:7]
    r = 7.25+5.42*(np.arange(7)+.5)/7
    err = [check(a,np.c_[5.42*(np.arange(4)+.5)/4,3.48*(np.log10(abs(clock[:4]))+11)/9],
                 "Time markers")]
    for pts,k in [(b,0),(c,1)]:
        err.append(check(pts,np.c_[r+(.17*k-.085),3.48*(np.log10(dist[:7,k])+10)/10],
                         "H1 markers"))
    need(re.findall(r"\{\$([+-])\$\}",src)==["+" if d>0 else "-" for d in clock[:4]],"Signs")
    RESULT["resolution"].update(points_on_log_axes=18,max_marker_error_cm=max(err))


if __name__=="__main__":
    field,gap,dist,clock = verify_data()
    heatmaps()
    modes()
    profiles(field)
    ranks(gap,dist,clock)
    RESULT["status"]="PASS"
    message = json.dumps(RESULT,indent=2,allow_nan=False)
    (BUILD/"plot-checks.json").write_text(message+"\n")
    print(message)
