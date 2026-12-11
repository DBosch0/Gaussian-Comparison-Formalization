# Nested (two-level) frozen interpolation for min-max problems with MANY saddle points, on Gram shells.
#   H_t(a,b) = sqrt(t) tr(L_a^T X R_b) + sqrt(1-t) [sqrt(alpha) tr(g^T R_b Ah) + tr(h^T L_a Bh)] + f(a,b)
#   finite index sets {L_a} on the shell L^T L/n=Q_L, {R_b} on R^T R/p=Q_R; arbitrary (non-convex) table f(a,b).
#   F(t) = -(1/(beta m)) E log sum_b [ sum_a exp(beta H_t(a,b)) ]^{-m}    (soft-min over R of soft-max over L)
# Claimed exact identity:  F'(t) = (beta n m / 2) E < Pi(x1,x2) >_diff,  Pi = <Gam_L^12 - Q_L , Gam_R^12 - Q_R>_F,
#   x1,x2 independent draws from the nested measure.  Pi = <symA,symB> + <skewG_L,skewG_R>, symA,symB >= 0 (matrix C-S).
# Consequence for k=1: F(1) >= F(0) for every beta, hence E minmax(original) >= E minmax(auxiliary) (Gordon), with any f.
import sys, numpy as np
from scipy.special import logsumexp
def shell(n,k,Q,N,rng):
    out=[]; Qh=np.real(np.linalg.cholesky(Q)).T if k>1 else np.sqrt(Q)
    for _ in range(N):
        U,_=np.linalg.qr(rng.standard_normal((n,k))); out.append(np.sqrt(n)*U@(Qh if k>1 else np.atleast_2d(Qh)))
    return np.array(out)
def setup(k,p,NL,NR,seed):
    n=2*p; rng=np.random.default_rng(seed)
    if k==1: QL=np.array([[1.0]]); QR=np.array([[0.7]])
    else:
        A=rng.standard_normal((k,k)); QL=A@A.T/k+0.5*np.eye(k); B=rng.standard_normal((k,k)); QR=B@B.T/k+0.5*np.eye(k)
    L=shell(n,k,QL,NL,rng); R=shell(p,k,QR,NR,rng)
    f=2.0*rng.standard_normal((NL,NR))                                  # arbitrary non-convex landscape: many saddles
    GL=np.einsum('aik,bil->abkl',L,L)/n; GR=np.einsum('aik,bil->abkl',R,R)/p   # cross-Grams
    Pi=np.einsum('abkl,cdkl->acbd',GL-QL,GR-QR)                       # Pi[a,a',b,b']
    sy=lambda G: (G+np.swapaxes(G,-1,-2))/2; sk=lambda G: (G-np.swapaxes(G,-1,-2))/2
    Pisym=np.einsum('abkl,cdkl->acbd',sy(GL)-QL,sy(GR)-QR); Pisk=np.einsum('abkl,cdkl->acbd',sk(GL),sk(GR))
    return dict(n=n,p=p,k=k,L=L,R=R,f=f,QL=QL,QR=QR,Pi=Pi,Pisym=Pisym,Pisk=Pisk,Ah=np.real(__import__('scipy').linalg.sqrtm(QL)),Bh=np.real(__import__('scipy').linalg.sqrtm(QR)))
def H(S,t,X,g,h):
    alpha=S['n']/S['p']
    Z=np.einsum('aik,ij,bjk->ab',S['L'],X,S['R'])
    Psi=np.sqrt(alpha)*np.einsum('jk,bjl,lk->b',g,S['R'],S['Ah'])[None,:]+np.einsum('ik,aij,jk->a',h,S['L'],S['Bh'])[:,None]
    return np.sqrt(t)*Z+np.sqrt(1-t)*Psi+S['f']
def Fsample(Hm,beta,m):
    lin=logsumexp(beta*Hm,axis=0)                       # log Z_in(b)
    return -logsumexp(-m*lin)/(beta*m), lin
def measure(Hm,beta,m):
    lin=logsumexp(beta*Hm,axis=0); om=np.exp(beta*Hm-lin[None,:]); pi=np.exp(-m*lin-logsumexp(-m*lin)); return om,pi
def check(k,p,NL,NR,beta,m,t,NS,seed=0):
    S=setup(k,p,NL,NR,seed); n=S['n']; rng=np.random.default_rng(seed+1); dt=1e-4
    lhs=[]; rhs=[]; rsym=[]; rsk=[]
    for _ in range(NS):
        X=rng.standard_normal((n,p))/np.sqrt(p); g=rng.standard_normal((p,k)); h=rng.standard_normal((n,k))
        Fp,_=Fsample(H(S,t+dt,X,g,h),beta,m); Fm,_=Fsample(H(S,t-dt,X,g,h),beta,m); lhs.append((Fp-Fm)/(2*dt))
        om,pi=measure(H(S,t,X,g,h),beta,m); w=om*pi[None,:]                 # joint weight of x=(a,b)
        for P,lst in [(S['Pi'],rhs),(S['Pisym'],rsym),(S['Pisk'],rsk)]:
            lst.append(beta*n*m/2*np.einsum('ab,cd,abcd->',w,w,P))
    lhs,rhs,rsym,rsk=map(np.array,(lhs,rhs,rsym,rsk)); d=lhs-rhs
    return lhs.mean(),rhs.mean(),d.mean(),d.std()/np.sqrt(NS),rsym.mean(),rsk.mean(),lhs.std()/np.sqrt(NS)
def gordon(k,p,NL,NR,NS,seed=0,beta=None):
    S=setup(k,p,NL,NR,seed); n=S['n']; rng=np.random.default_rng(seed+7); v1=[]; v0=[]
    for _ in range(NS):
        X=rng.standard_normal((n,p))/np.sqrt(p); g=rng.standard_normal((p,k)); h=rng.standard_normal((n,k))
        v1.append(H(S,1.0,X,g,h).max(0).min()); v0.append(H(S,0.0,X,g,h).max(0).min())
    v1,v0=np.array(v1),np.array(v0); d=v1-v0
    nsad=None
    return v1.mean(),v0.mean(),d.mean(),d.std()/np.sqrt(NS),S['Pisym'].min(),S['Pisk'].min()
if __name__=="__main__":
    print("== exact identity  F'(t) = (beta n m/2) E<Pi>_diff   (finite differences, common random numbers)")
    for k in [1,2]:
        for (beta,m,t) in [(0.5,0.5,0.3),(1.0,0.3,0.7)]:
            r=check(k,10,12,10,beta,m,t,4000)
            print("k=%d beta=%.1f m=%.1f t=%.1f: E[F']=%.5f  E[RHS]=%.5f  diff=%.5f+-%.5f (%.1f sigma) | RHS = sym-part %.5f (>=0) + skew-part %.5f"%(
                k,beta,m,t,r[0],r[1],r[2],r[3],abs(r[2])/r[3],r[4],r[5]),flush=True)
    print("== one-sided comparison at zero temperature: E minmax(original) - E minmax(aux), random non-convex f, many saddles")
    for k in [1,2]:
        for seed in range(3):
            v1,v0,d,e,ms,mk=gordon(k,20,40,40,4000,seed=seed)
            print("k=%d set %d: E V_orig=%.4f  E V_aux=%.4f  difference %.4f +- %.4f  | min over pairs of Pi_sym %.3f, of Pi_skew %.3f"%(k,seed,v1,v0,d,e,ms,mk),flush=True)
