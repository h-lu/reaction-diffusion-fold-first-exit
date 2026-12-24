"""Vector labels and curves, with densely sampled inline PDF images for fields.

Run after fields.py. All sources are embedded verbatim in first-exit.tex.
Image streams use the PDF ASCIIHex and Flate filters, with no external files.
"""
from pathlib import Path
import argparse
import json
import math
import zlib

import numpy as np

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"output"
FIG=ROOT/"figures"
DEST=ROOT/"build"/"artwork"
KEYS=("fields","amplitudes","profiles","resolution")
# Common luminance-ordered ramp from dark blue through green to light gold.
STOPS=np.array([[27,31,79],[41,69,127],[29,107,149],[17,144,146],
                [71,177,132],[164,207,111],[253,235,134]],float)
LIM=[(-.26,.18),(-.03,.09)]


def palette():
    r=np.linspace(0,len(STOPS)-1,256)
    return np.rint(np.array([np.interp(r,np.arange(len(STOPS)),s)
                             for s in STOPS.T]).T).astype(np.uint8)


def ramp(a,limits):
    lo,hi=limits
    if np.min(a)<lo or np.max(a)>hi:
        raise ValueError("Field outside the color scale")
    return palette()[np.rint(255*((a-lo)/(hi-lo))).astype(int)]


def literal(pixels,width,height):
    """PDF sample order goes from the upper left, one RGB triple per pixel."""
    raw=zlib.compress(pixels.tobytes(),9).hex()
    stream="\n".join(raw[i:i+112] for i in range(0,len(raw),112))
    # pdfTeX's local PDF literal sets its origin at the current TeX point.
    return (r"\pdfliteral{q "+f"{width*72/2.54:.6f} 0 0 {height*72/2.54:.6f} 0 0 cm "
            +f"BI /W {pixels.shape[1]} /H {pixels.shape[0]} /CS /RGB /BPC 8 "
             "/I false /F [/AHx /Fl] ID\n"+stream+"\n> EI Q}")


def num(x):
    return f"{x:.6f}".rstrip('0').rstrip('.') if abs(x)>.0000005 else "0"


def xy(x,y):
    return f"({num(x)},{num(y)})"


def decimal(t):
    if abs(t)<1.e-12:
        return "0"
    return f"{t:.5g}"


class Picture:
    def __init__(self):
        self.data=[r"""\begin{tikzpicture}[x=1cm,y=1cm,font=\small,
  axis/.style={black!80,line width=.43pt},
  guide/.style={black!33,line width=.33pt},
  uline/.style={ocean,line width=1.10pt,line join=round},
  vline/.style={rust,line width=1.12pt,dash pattern=on 4pt off 2pt,line join=round},
  other/.style={forest,line width=1.04pt,dash pattern=on 5pt off 1.7pt on 1pt off 1.7pt},
  still/.style={black!75,line width=.84pt,densely dotted}]
 \definecolor{ocean}{RGB}{19,86,159}
 \definecolor{rust}{RGB}{191,65,17}
 \definecolor{forest}{RGB}{0,119,99}"""]

    def add(self,cmd):
        self.data.append(" "+cmd)

    def draw(self,x,y,u,v,style="axis"):
        self.add(r"\draw["+style+"] "+xy(x,y)+" -- "+xy(u,v)+";")

    def node(self,x,y,label,style=""):
        self.add(r"\node[inner sep=1pt"+(","+style if style else "")+"] at "+xy(x,y)+" {"+label+"};")

    def dot(self,x,y,color,shape="circle",size=.052):
        if shape=="circle":
            self.add(r"\fill["+color+"] "+xy(x,y)+f" circle ({size}cm);")
        if shape=="diamond":
            self.add(r"\draw["+color+",line width=.9pt,fill=white] "+
                     " -- ".join(xy(x+dx*size,y+dy*size) for dx,dy in
                                 [(1,0),(0,1),(-1,0),(0,-1)])+" -- cycle;")

    def path(self,style,x,y):
        coords=[xy(a,b) for a,b in zip(x,y,strict=True)]
        self.add(r"\draw["+style+"] plot coordinates {\n"+
                 "\n".join("   "+" ".join(coords[i:i+5]) for i in range(0,len(coords),5))+"\n };")

    def frame(self,X,Y,w,h):
        self.add(r"\draw[axis] "+xy(X,Y)+" rectangle "+xy(X+w,Y+h)+";")

    def ticks(self,X,Y,w,h,xs,ys,show_x=True,show_y=True):
        for a,label in xs:
            self.draw(X+a,Y,X+a,Y-.065)
            if show_x:
                self.node(X+a,Y-.105,"$"+label+"$","anchor=north")
        for b,label in ys:
            self.draw(X-.065,Y+b,X,Y+b)
            if show_y:
                self.node(X-.09,Y+b,"$"+label+"$","anchor=east")

    def image(self,X,Y,w,h,rgb):
        self.node(X,Y,literal(rgb,w,h),"inner sep=0pt,outer sep=0pt,anchor=base west")

    def legend(self,x,y,style,label):
        self.draw(x,y,x+.57,y,style)
        self.node(x+.68,y,label,"anchor=west")

    def finish(self):
        return "\n".join(self.data+["\\end{tikzpicture}"])+"\n"


def modes_at(x,n):
    V=np.sqrt(2)*np.cos(np.pi*np.outer(x+.5,np.arange(n)))
    V[:,0]=1.
    return V


def fields(d,s):
    p=Picture()
    w,h=5.49,2.85
    T=s["reduced_contact"]
    end=s["event"]
    A=modes_at(d["x_pi"][::-1],24)
    for i,(X,which) in enumerate([(0.,"full"),(6.12,"zoom")]):
        t0=0. if i==0 else float(d["zoom_start"])
        pos=lambda t:w*(t-t0)/(end-t0)
        xs=([(pos(t),decimal(t)) for t in [0,.01,.02,.03]]+[(w,r"\theta_e")]
            if i==0 else [(pos(T+t*.001),decimal(t)) for t in [-1,-.5,0,.5]]+[(w,"0.865")])
        p.node(X+w/2,6.77,["Entire passage","Near contact and exit"][i])
        p.node(X+w/2,-.79,[r"Slow time $\theta$",r"$10^3(\theta-T_{24})$"][i])
        for j,(Y,key) in enumerate([(3.45,"u"),(0.,"v")]):
            samples=A@d[which+"_coeff"][:,j].T
            p.image(X,Y,w,h,ramp(samples,LIM[j]))
            p.frame(X,Y,w,h)
            p.ticks(X,Y,w,h,xs,[(0,r"-\tfrac12"),(h/2,"0"),(h,r"\tfrac12")],
                    show_y=i==0)
            if i==0:
                p.node(X-1.,Y+h*.5,r"$x/\pi$","rotate=90")
            else:
                p.draw(X+pos(T),Y,X+pos(T),Y+h,
                       "black!88,dashed,line width=.7pt,preaction={draw=white,line width=1.8pt,solid}")
            x,t=d[key+"_zero"+("_zoom" if i else "")].T
            p.path("black,line width=.72pt,preaction={draw=white,line width=1.9pt}",
                   X+pos(t),Y+(x+.5)*h)
            p.draw(X+w,Y,X+w,Y+h,"black,line width=1.04pt")
            if i==1:
                for t,space,sign in [(-.50,.285,["<",">"][j]),(.41,-.25,[">","<"][j])]:
                    p.node(X+pos(T+t*.001),Y+h*(.5+space),"$"+key+sign+"0$",
                           "fill=white,rounded corners=1.3pt,inner sep=2pt")
    for j,(Y,key,labels) in enumerate([(3.45,"u",[-.26,-.15,0,.10,.18]),
                                        (0.,"v",[-.03,0,.03,.06,.09])]):
        x=12.33
        bar=np.repeat(np.repeat(palette()[::-1,None,:],2,axis=0),32,axis=1)
        p.image(x,Y,.235,h,bar)
        p.frame(x,Y,.235,h)
        p.node(x+.12,Y+h+.275,"$"+key+"$")
        a,b=LIM[j]
        for t in labels:
            y=Y+h*(t-a)/(b-a)
            p.draw(x+.235,y,x+.30,y)
            p.node(x+.345,y,"$"+decimal(t)+"$","anchor=west")
    return p.finish()


def amplitudes(d,s):
    p=Picture()
    t=d["mode_theta"]
    T=s["reduced_contact"]
    e=s["event"]
    coeff=np.abs(d["mode_coeff"])
    # Both axes are affine, with one common ordinate scale per row.
    p.legend(2.36,7.78,"uline",r"$|\langle u e_j\rangle|$")
    p.legend(6.57,7.78,"vline",r"$|\langle v e_j\rangle|$")
    params=[(1,1.e3,16.,30.,[16,22,28]),(2,1.e3,0.,6.5,[0,3,6]),(3,1.e6,-4.,65.,[0,30,60])]
    for j,scale,lo,hi,ticks in params:
        h=2.00
        Y=(3-j)*2.35
        y=lambda v: Y+h*(v-lo)/(hi-lo)
        k=3 if j<3 else 6
        p.node(-1.13,Y+.5*h,rf"$j={j}$", "rotate=90")
        for X,w,mask in [(0.,6.58,t<=T),(7.1,4.65,t>=T)]:
            first=X==0.
            x=(lambda a: X+w*a/T) if first else (lambda a: X+w*(a-T)/(e-T))
            xs=([(x(a)-X,decimal(a)) for a in [0,.01,.02,.03]]+[(w,r"T_{24}")] if first
                else [(x(T+a*.001)-X,decimal(a)) for a in [0,.2,.4,.6]]+[(w,"0.865")])
            for z in ticks:
                if z!=lo:
                    p.draw(X,y(z),X+w,y(z),"guide")
            p.draw(X,Y,X+w,Y)
            p.draw(X,Y,X,Y+h)
            p.draw(X+w,Y,X+w,Y+h,"black!50,densely dotted")
            p.ticks(X,Y,w,h,xs,[(y(a)-Y,decimal(a)) for a in ticks] if first else [],
                    show_x=(j==3))
            for a,style in enumerate(["uline","vline"]):
                val=coeff[mask,a,j]*scale
                p.path(style,x(t[mask]),y(val))
                if not first:
                    p.dot(X+w,y(val[-1]),["ocean","rust"][a],["circle","diamond"][a],.059)
            if not first:
                p.node(X+w+.19,Y+h*.5,rf"$\times 10^{{-{k}}}$","anchor=west")
    p.node(3.29,7.14,r"Entrance to contact")
    p.node(9.425,7.14,r"Contact to first hit")
    p.node(3.29,-.84,r"Slow time $\theta$")
    p.node(9.425,-.84,r"$10^3(\theta-T_{24})$")
    return p.finish()


def spatial_axes(p,X,Y,w,h,lo,hi,ticks,title,show=True):
    yt=lambda a: Y+h*(a-lo)/(hi-lo)
    p.draw(X,Y,X+w,Y)
    p.draw(X,Y,X,Y+h)
    p.ticks(X,Y,w,h,[(0,r"-\tfrac12"),(w*.25,r"-\tfrac14"),(w*.5,"0"),
                      (w*.75,r"\tfrac14"),(w,r"\tfrac12")],
             [(yt(a)-Y,decimal(a)) for a in ticks],show_x=show)
    p.node(X+w/2,Y+h+.33,title)
    if show:
        p.node(X+w/2,Y-.78,r"$x/\pi$")
    return yt


def profiles(d,s):
    p=Picture()
    w,h=5.56,3.4
    x=(d["profile_x_pi"]+.5)*w
    prof=d["stage_fields"]
    means=d["stage_coeff"][:,:,0]
    # Upper pair. Each dotted rule spans the panel at a spatial mean.
    p.legend(2.44,9.09,"vline",r"Entry")
    p.legend(5.09,9.09,"other",r"$\theta=0.02$")
    p.legend(8.44,9.09,"uline","First hit")
    for j,(lo,hi,ticks) in enumerate([(-.27,.18,[-.2,-.1,0,.1]),
                                   (-.03,.09,[-.02,0,.02,.04,.06,.08])]):
        X,Y=j*7.25,4.68
        y=spatial_axes(p,X,Y,w,h,lo,hi,ticks,[r"(a) Fast field $u$",r"(b) Slow field $v$"][j],
                       show=False)
        for k,style in [(0,"vline"),(1,"other"),(6,"uline")]:
            p.draw(X,y(means[k,j]),X+w,y(means[k,j]),"still")
            p.path(style,X+x,y(prof[k,j]))
    # Freeze at the computed H=0 observation, using the actual slow field.
    y=spatial_axes(p,0,0,w,h,-.080,.045,[-.075,-.05,-.025,0,.025],
                   r"(c) Fast field near the fold")
    frozen=modes_at(d["profile_x_pi"],24)@d["H_equilibrium"]
    p.draw(0,y(0),w,y(0),"guide")
    p.path("other",x,y(prof[2,0]))
    p.path("uline",x,y(prof[4,0]))
    p.path("black!80,line width=.7pt",x,y(frozen))
    for a,b in zip(x[::10],y(frozen)[::10]):
        p.add(r"\draw[black!85,fill=white,line width=.67pt] "+xy(a,b)+" circle (.045cm);")
    p.node(.16,y(-.063),r"$T_{24}-4\eta^2$","anchor=west,forest")
    p.node(.14,y(-.0083),r"$\theta_H$","anchor=west,ocean")
    p.draw(.63,y(-.008),x[22],y(prof[4,0,22]),"ocean,thin")
    p.node(w-.1,y(.025),"Frozen fold","anchor=east")
    X=7.25
    y=spatial_axes(p,X,0,w,h,-.044,.044,[-.04,-.02,0,.02,.04],
                   r"(d) During the delay, $b=0$")
    p.draw(X,y(0),X+w,y(0),"still")
    p.path("uline",X+x,y(prof[5,0]))
    p.path("vline",X+x,y(prof[5,1]))
    p.node(X+.63,y(.014),"$u$","ocean")
    p.node(X+.63,y(-.035),"$v$","rust")
    return p.finish()


def resolution(d,s):
    p=Picture()
    # The first four time gaps stand well above the numerical comparison
    # error. The two full-field gaps remain resolved through rank seven.
    w,h=5.42,3.48
    for i,X in enumerate([0.,7.25]):
        n,low,top=(4,-11,-2) if i==0 else (7,-10,0)
        x=lambda r:X+w*(r-.5)/n
        y=lambda z:h*(z-low)/(top-low)
        p.draw(X,0,X+w,0)
        p.draw(X,0,X,h)
        levels=([-11,-9,-7,-5,-3] if i==0 else [-10,-8,-6,-4,-2,0])
        p.ticks(X,0,w,h,[(x(k)-X,str(k)) for k in range(1,n+1)],
                [(y(k),"10^{"+str(k)+"}") for k in levels])
        for k in levels[1:]:
            p.draw(X,y(k),X+w,y(k),"guide")
        p.node(X+w*.5,-.72,r"Rank $n$")
        if i==0:
            p.node(X+w*.5,h+.44,r"(a) $|\theta_{e,n}-\theta_{e,24}|$")
            for k,dt in enumerate(d["time_error_signed"][:n],1):
                u=x(k)
                z=y(math.log10(abs(dt)))
                p.draw(u,0,u,z,"black!48,line width=.6pt")
                p.dot(u,z,"forest",size=.071)
                p.node(u,z+.29,"$+$" if dt>0 else "$-$")
        else:
            p.node(X+w*.5,h+.44,r"(b) $H^1$ distance at the two hits")
            for k,(du,dv) in enumerate(d["field_errors"][:n],1):
                u=x(k)
                for a,err in enumerate([du,dv]):
                    p.dot(u+(-.085 if a==0 else .085),y(math.log10(err)),
                          ["ocean","rust"][a],["circle","diamond"][a],[.059,.081][a])
            p.dot(X+3.45,h-.57,"ocean",size=.059)
            p.node(X+3.72,h-.57,"$u$")
            p.dot(X+4.37,h-.57,"rust","diamond",.081)
            p.node(X+4.65,h-.57,"$v$")
    # One fixed cut in physical space, at each trajectory's own exit.
    X,Y=.9,-4.81
    w,h=10.92,2.76
    x= X+w*(d["profile_x_pi"]+.5)
    y=spatial_axes(p,X,Y,w,h,-10.6,10.6,[-10,-5,0,5,10],
                   r"(c) Rank $3$ minus rank $24$ at first exit, multiplied by $10^5$")
    p.draw(X,y(0),X+w,y(0),"guide")
    for j,style in enumerate(["uline","vline"]):
        p.path(style,x,y(1.e5*d["exit_gap_n3"][j]))
    p.node(x[7],y(3.8),"$u$","ocean")
    p.node(x[42],y(4.75),"$v$","rust")
    return p.finish()


def standalone(name,art):
    import subprocess
    import os
    import artwork
    from pypdf import PdfReader
    DEST.mkdir(parents=True,exist_ok=True)
    before=artwork.BEFORE.replace(r"\usepackage[T1]",r"""\usepackage[a4paper,left=28mm,right=28mm,top=25mm,bottom=25mm]{geometry}
\usepackage[T1]""")
    tex=DEST/(name+".tex")
    tex.write_text(before+art.rstrip()+artwork.AFTER)
    env=dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1798075164", FORCE_SOURCE_DATE="1")
    result=subprocess.run(["pdflatex","-no-shell-escape","-halt-on-error",
                           "-interaction=nonstopmode",tex.name],cwd=DEST,env=env,
                          capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-1700:])
    pdf=tex.with_suffix(".pdf")
    if len(PdfReader(pdf).pages)!=1:
        raise ValueError("Standalone page count")
    print(name,next(s for s in result.stdout.splitlines() if s.startswith("PLOTWIDTH")))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true",help="Compare external and embedded drawings")
    cli.add_argument("--export",action="store_true",help="Also compile separable PDFs")
    cli.add_argument("--only",choices=KEYS)
    args=cli.parse_args()
    d=dict(np.load(OUT/"fields.npz",allow_pickle=False))
    s=json.loads((OUT/"fields.json").read_text())
    for name in (KEYS if not args.only else [args.only]):
        art=globals()[name](d,s)
        path=FIG/(name+".tikz")
        if args.check:
            tex=(ROOT/"first-exit.tex").read_text()
            block="% BEGIN "+name+"\n"+art+"% END "+name
            if path.read_text()!=art or tex.count(block)!=1:
                raise ValueError("Generated artwork disagreement for "+name)
            print(name, "checked against data, TikZ and single TeX source")
        else:
            path.write_text(art)
        if args.export:
            standalone(name,art)


if __name__=="__main__":
    main()
