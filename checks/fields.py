"""Positive-parameter solutions of (C.1) at a single common entrance.

Uses dynamic.py only for the dealiased cosine model, the rank-12 inlet
and reduced contact. Time integration, frozen-height tests, field samples
and all cross-rank comparisons are here. No data are read from saved runs.
"""
from pathlib import Path
import math
import json
from types import SimpleNamespace

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from dynamic import Model, reduce

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output"
ETA, B0, RHO = .02, .04, .12
EPS = ETA**3
REF = 24
RANKS = [1,2,3,4,5,6,7,8,12,16,REF,32]
MAIN = dict(rtol=6.e-13, atol=6.e-17, max_step=40.)
# First index of a coefficient vector is the spatial mean.
def basis(x_over_pi, n):
    V = math.sqrt(2)*np.cos(np.pi*np.outer(np.asarray(x_over_pi)+.5,np.arange(n)))
    V[:,0] = 1.
    return V


def norm1(coeff):
    return np.sqrt(np.sum((1+np.arange(coeff.shape[-1])**2)*coeff**2, axis=-1))


def require(cond, message):
    if not cond:
        raise ValueError(message)


def evolution(n, u0, w, T, opts):
    """Shift fast time by T/eps for all n. Use exact mean and analytic Jacobian."""
    k = 3*n+1
    j = np.arange(n)
    V = math.sqrt(2)*np.cos(np.pi*np.outer((np.arange(k)+.5)/k, j))
    V[:,0] = 1.
    P = V.T/k
    lap = -np.diag(j*j)
    Y0 = np.r_[np.pad(u0,(0,max(0,n-len(u0))))[:n],
               np.pad(w,(0,max(0,n-len(w))))[1:n]]

    def rhs(r,y):
        u = y[:n]
        v = np.r_[B0-T-EPS*r, y[n:]]
        U, W = V@u,V@v
        A = P@((1+.8*U)*U**2)-v-j**2*u
        B = P[1:]@((1+60*U)*W**2)-j[1:]**2*v[1:]
        return np.concatenate((A,EPS*B))

    def jac(r,y):
        U, W = V@y[:n], B0-T-EPS*r+V[:,1:]@y[n:]
        return np.block([[lap+(P*(2*U+2.4*U**2))@V, -np.eye(n)[:,1:]],
                         [EPS*(P[1:]*(60*W**2))@V,
                          EPS*(lap[1:,1:]+(P[1:]*(2*(1+60*U)*W))@V[:,1:])]])

    def cross(r,y):
        return y[0]-RHO

    cross.terminal=True
    cross.direction=1
    sol=solve_ivp(rhs,(-T/EPS,6/ETA),Y0,method="Radau",jac=jac,
                  events=cross,dense_output=True,**opts)
    require(sol.status==1 and sol.y[0,:-1].max()<RHO,"Earlier crossing")
    # Radau has cubic dense output per step. Also test all real critical
    # points of each cubic on the open step for a missed crossing.
    ncrit=0
    for piece in sol.sol.interpolants:
        c1,c2,c3=piece.Q[0]
        for z in np.roots([3*c3,2*c2,c1]):
            if np.isreal(z) and 0 < z.real < 1:
                ncrit+=1
                require(piece.y_old[0]+np.polyval([c3,c2,c1,0.],z.real) < RHO,
                        "Earlier interior contact in dense output")
    time=T+EPS*sol.t[-1]
    velocity=rhs(sol.t[-1],sol.y[:,-1])[0]
    require(velocity>.01 and abs(sol.y[0,-1]-RHO)<5.e-14, "Hit state")

    def samples(theta):
        r=(np.atleast_1d(theta)-T)/EPS
        require(np.min(r)>=sol.t[0]-2.e-11 and np.max(r)<=sol.t[-1]+2.e-11,
                "Extrapolation in time")
        clipped=np.clip(r,sol.t[0],sol.t[-1])
        state=sol.sol(clipped).T
        return np.stack((state[:,:n],np.c_[B0-T-EPS*clipped,state[:,n:]]),axis=1)

    event=np.stack((sol.y[:n,-1],np.r_[B0-time,sol.y[n:,-1]]))
    raw=np.column_stack((sol.t, T+EPS*sol.t, sol.y[:n].T, B0-T-EPS*sol.t, sol.y[n:].T))
    return SimpleNamespace(time=time, speed=velocity, event=event, sample=samples,raw=raw,
                           steps=sol.t.size-1, critical=ncrit, initial=samples(0.)[0])


def height_event(path,m,T):
    # Locate a frozen elliptic fold of the *actual* slow field.
    # This auxiliary observation does not terminate integration.
    def fold(theta):
        z=path.sample(theta)[0,1,1:]
        a=brentq(lambda s:m.equilibrium(s,z).ba,-.02,.02,xtol=3.e-16)
        return m.equilibrium(a,z)

    def h(theta):
        return (B0-theta)-fold(theta).v[0]

    tH=brentq(h,T-1.e-5,T+1.e-5,xtol=2.e-17,rtol=1.e-15)
    f=fold(tH)
    require(abs(h(tH))<1e-14 and abs(f.ba)<1e-14,"Frozen contact")
    require(h(tH-1e-7)>0>h(tH+1e-7) and T<tH<B0<path.time,"Event ordering")
    return tH,f,h(T)


def zero_contour(path,field,start,end):
    """Space x/pi and slow time of the zero, ending at the event if necessary."""
    def value(x,theta):
        return float((basis([x],REF)@path.sample(theta)[0,field])[0])
    xmax=.5
    if field==1:
        xmax=brentq(lambda x:value(x,end),-.5,.5,xtol=1.e-15)
    xx=np.linspace(-.5,xmax,181)
    times=[brentq(lambda t:value(x,t),0.,end,xtol=1.e-16)
           for x in (xx if field==0 else xx[:-1])]
    if field: times.append(end)
    pts=np.c_[xx,times]
    if pts[0,1]<start:
        # Clip the v=0 curve exactly to the zoom, resample the visible part.
        left=brentq(lambda x:value(x,start),-.5,xmax,xtol=1.e-15)
        zoomtimes=np.linspace(start,end,41)
        zoomx=[brentq(lambda x:value(x,t),-.5,.5,xtol=1.e-15) for t in zoomtimes]
        require(abs(zoomx[0]-left)<2.e-14,"Zoom clipping")
        return pts,np.c_[zoomx,zoomtimes]
    return pts,pts


def main():
    OUT.mkdir(exist_ok=True)
    inlet=reduce(Model(12),5.e-14).inlet
    u0=inlet.u
    w=np.r_[B0,-.023,.006]
    m=Model(REF)
    contact=reduce(m,5.e-14)
    T=contact.T
    require(contact.defect<5.e-14,"Reduced contact")
    paths={n:evolution(n,u0,w,T,MAIN) for n in RANKS}
    ref=paths[REF]
    H,f,hT=height_event(ref,m,T)
    end=ref.time
    zoom=T-.001
    # Cell centres. Store raw modal coefficients; reconstructing physical
    # values on the archived grid is just a matrix product.
    x=(np.arange(420)+.5)/420-.5
    profiles=np.array([0.,.02,T-4*ETA**2,T,H,B0,end])
    sections=np.linspace(-.5,.5,121)
    stations=ref.sample(profiles)
    entire=end*(np.arange(1440)+.5)/1440
    near=zoom+(end-zoom)*(np.arange(960)+.5)/960
    # Cluster curve samples near contact and the first hit.
    slow=.5*T*(1-np.cos(np.linspace(0.,np.pi,121)))
    late=T+.5*(end-T)*(1-np.cos(np.linspace(0.,np.pi,151)))
    slow[-1],late[-1]=T,end
    mode_edges=np.r_[slow,late[1:]]
    coefs=ref.sample(mode_edges)
    data=dict(x_pi=x, full_theta=entire, zoom_theta=near, zoom_start=zoom,
              full_coeff=ref.sample(entire), zoom_coeff=ref.sample(near),
              stage_theta=profiles, stage_coeff=stations, profile_x_pi=sections,
              stage_fields=stations@basis(sections,REF).T, mode_theta=mode_edges,
              mode_coeff=coefs, H_equilibrium=f.u, reduced_u=contact.u,
              reduced_v=contact.v, u_i=u0, w=w, ranks=RANKS)
    for j,key in enumerate(["u","v"]):
        full,nearby=zero_contour(ref,j,zoom,end)
        data[key+"_zero"]=full
        data[key+"_zero_zoom"]=nearby
    events=[]
    for n,path in paths.items():
        padded=np.pad(path.event,((0,0),(0,32-n)))
        events.append(padded)
        data["initial_"+str(n)]=path.initial
    data["exit_coeff"]=np.stack(events)
    delta=data["exit_coeff"]-data["exit_coeff"][RANKS.index(REF)]
    errors=norm1(delta)
    data["theta_e"]=np.array([p.time for p in paths.values()])
    data["field_errors"]=errors
    data["time_error_signed"]=data["theta_e"]-end
    data["exit_gap_n3"]=delta[RANKS.index(3)]@basis(sections,32).T
    np.savez_compressed(OUT/"fields.npz",**data)
    np.savez_compressed(OUT/"field-runs.npz",**{f"rank_{n}":p.raw for n,p in paths.items()})
    # Values at the two endpoints and the interior of each spatial slice.
    rows=[]
    for k,theta in enumerate(profiles):
        for j,r in enumerate(sections):
            rows.append([theta,theta/EPS,r*np.pi,r,*data["stage_fields"][k,:,j],*stations[k,:,0]])
    np.savetxt(OUT/"slices.csv",rows,delimiter=",",fmt="%.17g",
               header="theta,t,x,x_over_pi,u,v,a,b",comments="")
    np.savetxt(OUT/"exit-errors.csv",
               np.column_stack((RANKS,data["theta_e"],data["time_error_signed"],errors)),
               delimiter=",",fmt="%.17g",header="rank,theta_e,signed_time_gap,H1_u,H1_v",comments="")
    summary=dict(L=math.pi,h=1,b0=B0,rho=RHO,eta=ETA,eps=EPS,
                 hom_u=brentq(lambda a:a*a*(1+.8*a)-B0,-.35,-.1),
                 inlet_rank=12,reference_rank=REF,options=MAIN,rank_test=32,
                 reduced_contact=T, reduced_fast_mean=contact.a,
                 reduced_residual=contact.defect, actual_height_zero=H,
                 height_at_reduced_time=hT,height_zero_residual=B0-H-f.v[0],
                 stationary_Ba_residual=f.ba, frozen_fast_mean=f.a,
                 event=end,event_speed=ref.speed, delay=end-T,
                 inner_event=(end-T)/ETA**2,stage_theta=profiles.tolist(),
                 mean_values=stations[:,:,0].tolist(),
                 stage_left_center_right=data["stage_fields"][:,:,[0,60,120]].tolist(),
                 cases=[])
    summary["inlet_X1"]=[float(norm1(u0-np.r_[summary["hom_u"],np.zeros(11)])),
                         float(norm1(np.r_[0.,w[1:]]))]
    for i,(n,p) in enumerate(paths.items()):
        summary["cases"].append(dict(rank=n,time=p.time,speed=p.speed,
              residual=p.event[0,0]-RHO,steps=p.steps,interior_extrema=p.critical,
              time_minus_reference=p.time-end,H1=errors[i].tolist()))
    (OUT/"fields.json").write_text(json.dumps(summary,indent=2,allow_nan=False)+"\n")
    print(json.dumps(summary,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
