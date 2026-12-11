# Shared definitions: BEN formulation (nonlinear loss defined by its conjugate), Legendre-Galerkin in time.
import numpy as np
from numpy.polynomial import legendre as Lg
T,lam,sigeps=2.0,0.3,0.5
A_,kap=1.0,float(__import__("os").environ.get("KAP","2.0"))                         # l*(v)= v^2/(2A) + kap (sqrt(1+v^2)-1)  =>  l'' in [1/(1/A+kap), A]
def lstar(v,xp=np):  return v*v/(2*A_)+kap*(xp.sqrt(1+v*v)-1)
def lstar1(v): return v/A_+kap*v/np.sqrt(1+v*v)
def lstar2(v): return 1/A_+kap/(1+v*v)**1.5
def basis(K,Q=24):
    phis=lambda t: np.array([np.sqrt((2*l+1)/T)*Lg.legval(2*t/T-1,[0]*l+[1]) for l in range(K)])
    def Phi_at(tt):
        x,w=Lg.leggauss(40); x=(x+1)*tt/2; w=w*tt/2; return (phis(x)*w).sum(1)
    tq,wq=Lg.leggauss(Q); tq=(tq+1)*T/2; wq=wq*T/2
    P=phis(tq); Pint=np.array([Phi_at(t) for t in tq]).T
    G=(P*wq)@Pint.T                    # G[l,k] = int phi_l Phi_k : Legendre coefficients of W
    return dict(P=P,Pint=Pint,wq=wq,G=G,PT=Phi_at(T),m=(P*wq).sum(1))
SRCSCALE=float(__import__("os").environ.get("SRCSCALE","1"))
def srcsd(K): return SRCSCALE/np.arange(1,K+1)   # colored sources
