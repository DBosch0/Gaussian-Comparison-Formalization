# Uniform-in-n Galerkin convergence for BEN (original problem, no sources): K-saddle vs exact gradient-flow ODE.
import sys, numpy as np, warnings; warnings.filterwarnings("ignore")
from bencore import *
from scipy.integrate import solve_ivp
alpha=2.0
def lprime(r):                       # l' = (psi*')^{-1}, vectorised Newton
    v=r*A_/(1+A_*kap) 
    for _ in range(60): v=v-(lstar1(v)-r)/lstar2(v)
    return v
def run(p,K,seed,Q=40):
    n=int(alpha*p); rng=np.random.default_rng(seed); X=rng.standard_normal((n,p))/np.sqrt(p); eps=sigeps*rng.standard_normal(n)
    b=basis(K,Q); P,Pint,wq,G,PT=b['P'],b['Pint'],b['wq'],b['G'],b['PT']; k=2*K; I=np.eye(K); Z0=np.zeros((K,K))
    J=np.block([[G,Z0],[Z0,I]]); Ji=np.linalg.inv(J); MW=(Pint*wq)@Pint.T
    HpR=Ji.T@np.block([[lam*MW+np.outer(PT,PT),I],[I,-lam*I]])@Ji
    L=np.zeros((n,k)); R=np.zeros((p,k))
    for it in range(40):
        V1=L[:,:K]@P; V2=L[:,K:]@P
        g1=((-lstar1(V1)-eps[:,None])*wq)@P.T; g2=((lstar1(V2)+eps[:,None])*wq)@P.T
        gL=X@R+np.hstack([g1,g2]); gR=X.T@L+R@HpR
        D=np.zeros((n,k,k)); D[:,:K,:K]=-np.einsum('mq,kq,lq->mkl',wq*lstar2(V1),P,P); D[:,K:,K:]=np.einsum('mq,kq,lq->mkl',wq*lstar2(V2),P,P)
        Di=np.linalg.inv(D)                                   # Schur complement onto R
        S=np.kron(np.eye(p),HpR)-np.einsum('ia,ib,ikl->akbl',X,X,Di,optimize=True).reshape(p*k,p*k)
        rhs=-gR.ravel()+np.einsum('ia,ikl,il->ak',X,Di,gL).ravel()
        dR=np.linalg.solve(S,rhs).reshape(p,k); dL=-np.einsum('ikl,il->ik',Di,gL+X@dR)
        L,R=L+dL,R+dR
        if max(np.abs(dL).max(),np.abs(dR).max())<1e-12: break
    a=R[:,:K]@np.linalg.inv(G.T)                              # w' coefficients;  w(t)=a.Phi(t)
    tt=np.linspace(0,T,41)
    from numpy.polynomial import legendre as Lg
    phis=lambda t: np.array([np.sqrt((2*l+1)/T)*Lg.legval(2*t/T-1,[0]*l+[1]) for l in range(K)])
    def Phi_at(t):
        x,w=Lg.leggauss(40); x=(x+1)*t/2; w=w*t/2; return (phis(x)*w).sum(1)
    Wk=np.array([a@Phi_at(t) for t in tt]).T
    sol=solve_ivp(lambda t,w: -X.T@lprime(X@w-eps)-lam*w,[0,T],np.zeros(p),t_eval=tt,rtol=1e-12,atol=1e-13)
    err=np.sqrt(np.trapezoid(np.sum((Wk-sol.y)**2,0),tt)/p); nrm=np.sqrt(np.trapezoid(np.sum(sol.y**2,0),tt)/p)
    return err/nrm, it
Ks=[int(x) for x in sys.argv[1].split(',')]; ps=[int(x) for x in sys.argv[2].split(',')]; ns=int(sys.argv[3])
print("relative L2([0,T]) error of Galerkin w_K vs gradient flow, normalised per coordinate (mean over %d seeds)"%ns)
print("   p \\ K "+"".join("%10d"%K for K in Ks))
for p in ps:
    print("%6d   "%p+"".join("%10.2e"%np.mean([run(p,K,s)[0] for s in range(ns)]) for K in Ks),flush=True)
