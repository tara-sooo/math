import numpy as np
from scipy.optimize import differential_evolution
from math import pi,sqrt,cos,sin
A=3*sqrt(3)/2
s=sqrt(A)
quantile_p=np.r_[np.linspace(1/192,191/192,191),1.0]
def H_positive(r,theta):
    x=cos(theta)
    u=(x+sqrt(3)*sin(theta))/2
    v=(x-sqrt(3)*sin(theta))/2
    d0=sqrt(3)/2
    w0=2*d0/x
    a=np.minimum(r,v)
    b=np.clip(r-v,0,u-v)
    c=np.clip(r-u,0,x-u)
    m=w0*a+w0*b-d0/(x*u)*b*b/2
    if v>1e-13:
        m+=(d0/u)*c-d0/(u*v)*c*c/2
    return m/A
def Q_positive(r,phi):
    p=s*min(cos(phi),sin(phi))
    q=s*max(cos(phi),sin(phi))
    if p<1e-15:return np.minimum(r,q/2)/q
    H=(p+q)/2
    C=(q-p)/2
    a=np.minimum(r,C)
    b=np.clip(r-C,0,p)
    return a/q+b/q-b*b/(2*p*q)
def folds(r,c,model,theta):
    ur=r-c
    lr=-r-c
    return np.sign(ur)*model(np.abs(ur),theta)-np.sign(lr)*model(np.abs(lr),theta)
def quantile(c,model,p,high):
    lo=np.zeros(len(quantile_p))
    hi=lo+high
    for _ in range(30):
        at=(lo+hi)/2
        ge=folds(at,c,model,p)>=quantile_p
        hi=np.where(ge,at,hi)
        lo=np.where(ge,lo,at)
    q=(lo+hi)/2
    q[-1]=high
    return q
def objective(a):
    th,ph,c,C=a
    x,H=cos(th),s*(sin(ph)+cos(ph))/2
    if (c+C)>(x+H): return c+C-x-H+.06
    u=quantile(c,H_positive,th,c+x)
    v=quantile(C,Q_positive,ph,C+H)
    return np.max(np.abs(u-v))
best=differential_evolution(objective,[(0,pi/6),(0,pi/4),(0,1.2),(0,1.2)],popsize=12,maxiter=180,seed=391472,tol=1e-8,polish=True)
print(f"EXPLORATORY sampled folded W_inf ~ {best.fun:.9g}")
print("theta,phi,hex_abs_center,square_abs_center",*(f"{z:.9g}" for z in best.x))
