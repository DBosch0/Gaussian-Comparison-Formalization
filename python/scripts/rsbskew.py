# k=2 obstruction test: orbit index sets L_a = L0 O(theta_a), R_b = R0 O(phi_b) on the shells Q_L=Q_R=I,
# landscape f(theta,phi) = c cos(theta+phi) aligning theta ~ -phi. Then for pairs
#   Pi = <O(dth)-I, O(dph)-I>_F = 2(1-cos dth)(1-cos dph) + 2 sin dth sin dph   (sym part >= 0, skew part can be < 0)
# We measure (i) E<Pi>_diff, E<Pi_sym>, E<Pi_skew> under the nested measure along t, i.e. the sign of F'(t);
# (ii) the zero-temperature comparison E minmax(original) - E minmax(aux).
import sys, numpy as np
from scipy.special import logsumexp
rng0=np.random.default_rng(3)
def rot(th): c,s=np.cos(th),np.sin(th); return np.array([[c,-s],[s,c]])
def build(p,N,c):
    n=2*p; th=2*np.pi*np.arange(N)/N
    L0,_=np.linalg.qr(rng0.standard_normal((n,2))); L0*=np.sqrt(n)
    R0,_=np.linalg.qr(rng0.standard_normal((p,2))); R0*=np.sqrt(p)
    L=np.array([L0@rot(t) for t in th]); R=np.array([R0@rot(t) for t in th])
    f=c*np.cos(th[:,None]+th[None,:])
    d=th[:,None]-th[None,:]
    Psym=2*np.einsum('ab,cd->acbd',1-np.cos(d),1-np.cos(d))            # [L1,R1,L2,R2]
    Psk=2*np.einsum('ab,cd->acbd',np.sin(d),np.sin(d))
    return dict(n=n,p=p,L=L,R=R,f=f,Psym=Psym,Psk=Psk)
def H(S,t,X,g,h):
    a=S['n']/S['p']
    Z=np.einsum('aik,ij,bjk->ab',S['L'],X,S['R'])
    Psi=np.sqrt(a)*np.einsum('jk,bjk->b',g,S['R'])[None,:]+np.einsum('ik,aik->a',h,S['L'])[:,None]
    return np.sqrt(t)*Z+np.sqrt(1-t)*Psi+S['f']
def run(p,N,c,beta,m,ts,NS):
    S=build(p,N,c); n=S['n']; rng=np.random.default_rng(1); out=[]
    for t in ts:
        sy=[];sk=[]
        for _ in range(NS):
            X=rng.standard_normal((n,p))/np.sqrt(p); g=rng.standard_normal((p,2)); h=rng.standard_normal((n,2))
            Hm=beta*H(S,t,X,g,h); lin=logsumexp(Hm,axis=0); om=np.exp(Hm-lin[None,:]); pi=np.exp(-m*lin-logsumexp(-m*lin)); w=om*pi[None,:]
            sy.append(np.einsum('ab,cd,abcd->',w,w,S['Psym'])); sk.append(np.einsum('ab,cd,abcd->',w,w,S['Psk']))
        sy,sk=np.array(sy),np.array(sk); tot=sy+sk
        out.append((t,sy.mean(),sk.mean(),tot.mean(),tot.std()/np.sqrt(NS)))
    return out
def zeroT(p,N,c,NS):
    S=build(p,N,c); n=S['n']; rng=np.random.default_rng(2); d=[]
    for _ in range(NS):
        X=rng.standard_normal((n,p))/np.sqrt(p); g=rng.standard_normal((p,2)); h=rng.standard_normal((n,2))
        d.append(H(S,1,X,g,h).max(0).min()-H(S,0,X,g,h).max(0).min())
    d=np.array(d); return d.mean(),d.std()/np.sqrt(NS)
if __name__=="__main__":
    p=10; N=24
    print("== sign of F'(t)/(beta n m/2) = E<Pi>_diff = E<Pi_sym> + E<Pi_skew>, orbit sets, f=c cos(theta+phi)")
    for c,beta,m in [(0.0,1.0,0.5),(20.0,1.0,0.5),(60.0,2.0,0.5),(200.0,2.0,0.5)]:
        for (t,a,b,tot,e) in run(p,N,c,beta,m,[0.0,0.5,1.0],1500):
            print("c=%5.0f beta=%.1f m=%.1f t=%.1f:  sym %.4f  skew %+.4f  total %+.4f +- %.4f"%(c,beta,m,t,a,b,tot,e),flush=True)
    print("== zero-temperature comparison E[V_orig - V_aux]")
    for c in [0.0,20.0,60.0,200.0]:
        d,e=zeroT(p,N,c,3000); print("c=%5.0f: %.4f +- %.4f"%(c,d,e),flush=True)
