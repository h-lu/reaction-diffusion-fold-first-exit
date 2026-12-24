"""Independent numerical checks of the new field data, plus controlled refinements.

The independent path uses convolution, an integrated slow mean, BDF and
a separate time origin. A bordered stationary problem locates H=0. Only
the final same-method refinement imports the production integrator.
"""
from pathlib import Path
import json
import math
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root, brentq

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"output"
BUILD=ROOT/"build"


def need(ok, name):
    if not ok:
        raise RuntimeError(name)


def maximum(a):
    return float(np.max(np.abs(a)))


def equilibrium_at_entry():
    w=np.array([.04,-.023,.006]+[0.]*9)
    mu=np.arange(12)**2
    sol=root(lambda u: convolution(u,w)[0]-mu*u-w, np.r_[-.22,np.zeros(11)],
             method="hybr",tol=1.e-13)
    need(maximum(sol.fun)<3.e-16,"Initial elliptic equation")
    return sol.x,w


def convolution(u,v):
    n=len(u)
    def even(f):
        return np.concatenate([f[:0:-1]/math.sqrt(2.),f[:1],f[1:]/math.sqrt(2.)])
    def terms(series):
        mid=len(series)//2
        a=series[mid:mid+n].copy()
        a[1:]*=math.sqrt(2.)
        return a
    x,y=even(u),even(v)
    xx,yy=np.convolve(x,x),np.convolve(y,y)
    return terms(xx)+.8*terms(np.convolve(x,xx)),terms(yy)+60*terms(np.convolve(x,yy))


def spatial_matrix(n,x):
    A=math.sqrt(2.)*np.cos(np.outer(np.asarray(x)*np.pi+np.pi/2,np.arange(n)))
    A[:,0]=1
    return A


def verify_folds(n, start, sample):
    # An exact midpoint grid of 4n, independent of the 3n+1 grid.
    V=spatial_matrix(n,(np.arange(4*n)+.5)/(4*n)-.5)
    P=V.T/(4*n)
    mu=np.arange(n)**2

    def stationary(u):
        U=V@u
        return P@(U**2+.8*U**3)-mu*u

    def linear(u):
        U=V@u
        return (P*(2*U+2.4*U**2))@V-np.diag(mu)

    def tangent(a,state):
        u=np.r_[a,state[1:]]
        v=stationary(u)
        vtheta=P@((1+60*(V@u))*(V@v)**2)-mu*v
        vtheta[0]=-1
        A=linear(u)
        return np.linalg.solve(np.column_stack((vtheta,-A[:,1:])),A[:,0])

    def turn(a,state):
        return tangent(a,state)[0]

    w=np.zeros(n)
    w[:3]=[.04,-.023,.006]
    s=root(lambda u:stationary(u)-w,start,jac=linear,tol=1e-13)
    need(maximum(s.fun)<1.e-14,"Independent stationary start")
    turn.terminal=True
    turn.direction=-1
    red=solve_ivp(tangent,(s.x[0],.01),np.r_[0.,s.x[1:]],method="DOP853",
                  atol=3.e-17,rtol=5.e-14,events=turn)
    need(red.status==1,"Independent fold")
    T=red.y[0,-1]
    ustar=np.r_[red.t[-1],red.y[1:,-1]]
    vstar=stationary(ustar)
    eig,vec=np.linalg.eigh(linear(ustar))
    need(abs(eig[-1])<1.e-12 and eig[-2]<-.5 and abs(T+vstar[0]-.04)<5.e-14,
         "Reduced eigenvalue or clock")
    # Solve F(u)-v(theta)=0, L(u)phi=0, phi_0=1 simultaneously for
    # u, the nonconstant kernel coordinates and theta. Do not minimize b.
    def bordered(y):
        u=y[:n]
        phi=np.r_[1.,y[n:-1]]
        v=sample([y[-1]])[0,1]
        return np.r_[stationary(u)-v,linear(u)@phi]

    guess=np.r_[ustar,vec[1:,-1]/vec[0,-1],T]
    hit=root(bordered,guess,method="hybr",tol=1.e-12)
    eq=hit.x[:n]
    thetaH=hit.x[-1]
    eigH=np.linalg.eigvalsh(linear(eq))
    need(maximum(hit.fun)<3.e-13 and eigH[-2]<-.5 and abs(eigH[-1])<1.e-12
         and T<thetaH<.04,"Bordered fold test")
    return T,ustar,vstar,thetaH,eq,maximum(hit.fun),eigH[-2:]


def independent(n,entry):
    # Change independent variable and integrate b as an unknown.
    j2=np.arange(n)**2
    initial=np.zeros((2,n))
    for row,values in zip(initial,entry):
        row[:min(n,12)]=values[:n]

    def system(s,y):
        u,v=y.reshape(2,n)
        f,g=convolution(u,v)
        g[0]=-1
        return np.concatenate((50*(f-v-j2*u),.0004*(g-j2*v)))

    def stop(s,y):
        return y[0]-.12

    stop.terminal=True
    stop.direction=1
    sol=solve_ivp(system,(-.0395/.0004,5.),initial.ravel(),method="BDF",dense_output=True,
                  rtol=2.e-13,atol=2.e-17,events=stop,max_step=.4)
    end=.0395+.0004*sol.t[-1]
    speed=system(sol.t[-1],sol.y[:,-1])[0]/50
    need(sol.status==1 and sol.y[0,:-1].max()<.12 and
         abs(sol.y[0,-1]-.12)<1.e-13 and speed>.01, "BDF event")
    drift=maximum(sol.y[n]+.0395+.0004*sol.t-.04)
    need(drift<3.e-14,"Integrated clock drift")

    def sample(theta):
        loc=(np.asarray(theta)-.0395)/.0004
        need(max(loc)-sol.t[-1]<1e-8 and min(loc)>=sol.t[0]-1e-12,"Sampling beyond event")
        return sol.sol(np.clip(loc,sol.t[0],sol.t[-1])).T.reshape(-1,2,n)

    return end,sol.y[:,-1].reshape(2,n),sample,speed,drift


def h1(fields):
    return np.linalg.norm(fields*np.hypot(1,np.arange(fields.shape[-1])),axis=-1)


def compare_paths(sample,d):
    diff=np.zeros(2)
    total=0
    for prefix in ["full","zoom","stage","mode"]:
        test=sample(d[prefix+"_theta"])
        stored=d[prefix+"_coeff"]
        size=max(test.shape[-1],stored.shape[-1])
        delta=np.zeros((len(test),2,size))
        delta[:,:,:test.shape[-1]]=test
        delta[:,:,:stored.shape[-1]]-=stored
        diff=np.maximum(diff,np.max(h1(delta),axis=0))
        total+=len(delta)
    return dict(grid_points=total,sampled_H1=diff.tolist())


def compare_contours(sample,d):
    offsets={}
    for j,key in enumerate(["u","v"]):
        for suffix in ["","_zoom"]:
            c=key+"_zero"+suffix
            x,t=d[c].T
            value=sample(t)[:,j]
            err=maximum(np.sum(value*spatial_matrix(24,x),axis=1))
            need(err<4.e-9,"Zero contour "+c)
            offsets[c]=err
    return offsets


def refinement(d):
    from fields import evolution, height_event
    from dynamic import Model
    T=float(d["stage_theta"][3])
    test=[]
    for n,rtol,step in [(16,6e-13,40.),(32,6e-13,40.),(24,1.5e-13,12.),(32,1.5e-13,12.)]:
        path=evolution(n,d["u_i"],d["w"],T,dict(rtol=rtol,atol=rtol*1.e-4,max_step=step))
        h,_,_=height_event(path,Model(n),T)
        earlier=path.time
        def on_common_grid(t):
            return path.sample(np.minimum(earlier,t))
        diag=compare_paths(on_common_grid,d)
        difference=np.pad(path.event,((0,0),(0,32-n)))-d["exit_coeff"][list(d["ranks"]).index(24)]
        diag.update(rank=n,rtol=rtol,atol=rtol*1.e-4,max_fast_step=step,steps=path.steps,
                    event_change=abs(path.time-d["stage_theta"][-1]),
                    height_time_change=abs(h-d["stage_theta"][4]),exit_H1=h1(difference).tolist())
        need(diag["event_change"]<4e-13 and max(diag["sampled_H1"])<1e-9
             and max(diag["exit_H1"])<1e-11 and diag["height_time_change"]<1e-12,
             "Rank or tolerance convergence")
        test.append(diag)
    return test


def main():
    d=dict(np.load(OUT/"fields.npz",allow_pickle=False))
    rec=json.loads((OUT/"fields.json").read_text())
    entry=equilibrium_at_entry()
    result={"initial_equilibrium_change":maximum(entry[0]-d["u_i"])}
    need(result["initial_equilibrium_change"]<2.e-14,"Inlet")
    result["independent_cases"]=[]
    q=list(d["ranks"]).index(24)
    other=[]
    for i,n in enumerate(d["ranks"]):
        end,state,sample,speed,drift=independent(int(n),entry)
        chk=np.pad(state,((0,0),(0,32-int(n))))
        other.append(chk)
        err=h1(chk-d["exit_coeff"][i])
        dt=abs(end-d["theta_e"][i])
        need(dt<4.e-13 and max(err)<2.e-10 and abs(rec["cases"][i]["speed"]-speed)<1e-10,
             "Independent exit")
        result["independent_cases"].append(dict(rank=int(n),theta=end,time_change=dt,
                  exit_H1=err.tolist(),clock_drift=drift,speed=speed))
        if n!=24: continue
        T,u,v,H,f,r,eig=verify_folds(24,np.pad(entry[0],(0,12)),sample)
        result["folds"]=dict(T=T,T_diff=abs(T-rec["reduced_contact"]),
             reduced_profile_change=max(maximum(u-d["reduced_u"]),maximum(v-d["reduced_v"])),
             theta_H=H,H_diff=abs(H-rec["actual_height_zero"]),
             frozen_profile_change=maximum(f-d["H_equilibrium"]),
             bordered_residual=r,largest_eigenvalues=eig.tolist())
        need(max(result["folds"][k] for k in ["T_diff","H_diff","reduced_profile_change",
             "frozen_profile_change"])<1e-11,"Independent folds")
        result["BDF"]=compare_paths(sample,d)
        need(max(result["BDF"]["sampled_H1"])<3.e-9,"BDF along the passage")
        result["BDF"]["contour_defects"]=compare_contours(sample,d)
        # Mid-segment checks on the physical size of the printed mode curves.
        tt=d["mode_theta"]
        half=sample((tt[:-1]+tt[1:])/2)
        tab=np.abs(d["mode_coeff"][:,:,1:4])
        diff=np.abs(half[:,:,1:4])-.5*(tab[1:]+tab[:-1])
        mm=20.*np.abs(diff)*np.array([1.e3/14.,1.e3/6.5,1.e6/69.])
        result["BDF"]["midpoint_departure_mm_by_mode"]=np.max(mm,axis=(0,1)).tolist()
        need(maximum(mm)<.05,"Printed mode sampling")
        signs=[]
        for dt,x in [(-.00050,.285),(.00041,-.25)]:
            signs.append(sample([T+dt])[0]@spatial_matrix(24,[x])[0])
        need(np.array_equal(np.sign(signs),[[-1,1],[1,-1]]),"Sign annotations")
        result["BDF"]["sign_labels_u_v"]=np.array(signs).tolist()
        spatial=spatial_matrix(24,d["profile_x_pi"])
        profiles=sample(d["stage_theta"])@spatial.T
        result["profiles"]=maximum(profiles-d["stage_fields"])
        need(result["profiles"]<1.e-9,"Physical profiles")
    other=np.stack(other)
    err=h1(other-other[q])
    t=np.array([v["theta"] for v in result["independent_cases"]])
    comparison=np.abs((t-t[q])[:4]/d["time_error_signed"][:4]-1)
    fields=np.abs(err[:7]/d["field_errors"][:7]-1)
    result["plotted_rank_errors"]=dict(max_relative_time=maximum(comparison),
        max_relative_fields=maximum(fields),
        n3_spatial_gap_change=maximum((other[2]-other[q])@spatial_matrix(32,d["profile_x_pi"]).T
                                      -d["exit_gap_n3"]))
    need(maximum(comparison)<.008 and maximum(fields)<.02, "Precision of plotted rank gaps")
    result["refinement_against_rank24"]=refinement(d)
    # Check all numerical bounds reported in the text against these runs.
    need(max(result["BDF"]["sampled_H1"])<7e-11 and
         result["independent_cases"][q]["time_change"]<4e-14 and
         maximum(comparison)<.0003 and
         max(k["event_change"] for k in result["refinement_against_rank24"])<1e-14,
         "Numerical comparisons reported in Appendix C")
    result["status"]="PASS"
    BUILD.mkdir(exist_ok=True)
    message=json.dumps(result,indent=2,allow_nan=False)
    (BUILD/"field-checks.json").write_text(message+"\n")
    print(message)


if __name__=="__main__":
    main()
