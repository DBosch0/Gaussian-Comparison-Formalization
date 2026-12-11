# Uniform-in-n stability of gradient flow under strongly convex regularisation of a merely convex problem:
#   loss l0(z)=log cosh z (l''->0), regulariser r0(w)=gam(sqrt(1+w^2)-1) (r''->0);  perturbed: r0+eps/2 w^2, l0+del/2 z^2.
# Claim (Lemma): sup_t |w_{eps,del}(t)-w_0(t)|/sqrt(p) <= C(T)(eps+del), and the same for the dual field v=l'(Xw-y).
import numpy as np, sys
from scipy.integrate import solve_ivp
T,alpha,gam,sig=2.0,2.0,1.0,0.5
def flow(X,y,eps,dl):
    def rhs(t,w):
        z=X@w-y; return -X.T@(np.tanh(z)+dl*z)-(gam*w/np.sqrt(1+w*w)+eps*w)
    tt=np.linspace(0,T,81); sol=solve_ivp(rhs,[0,T],np.zeros(X.shape[1]),t_eval=tt,rtol=1e-10,atol=1e-12)
    W=sol.y; Z=X@W-y[:,None]; V=np.tanh(Z)+dl*Z; return W,V
print("ratio  sup_t |w_ed - w_0|/sqrt(p) / (eps+del)   [and same for v/sqrt(n)], mean over 3 seeds")
print("     p   eps=del=0.1         0.03              0.01")
for p in [int(a) for a in sys.argv[1].split(',')]:
    n=int(alpha*p); row=[]
    for e in [0.1,0.03,0.01]:
        rw=[];rv=[]
        for sd in range(3):
            rng=np.random.default_rng(sd); X=rng.standard_normal((n,p))/np.sqrt(p); y=sig*rng.standard_normal(n)
            W0,V0=flow(X,y,0,0); W1,V1=flow(X,y,e,e)
            rw.append(np.max(np.linalg.norm(W1-W0,axis=0))/np.sqrt(p)/(2*e)); rv.append(np.max(np.linalg.norm(V1-V0,axis=0))/np.sqrt(n)/(2*e))
        row.append("%.4f / %.4f"%(np.mean(rw),np.mean(rv)))
    print("%6d   "%p+"   ".join(row),flush=True)
