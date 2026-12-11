# beta^{-1/2} expansion test on the k=2 rotation-orbit model, at large n.
#   L = L0 O(theta), R = R0 O(phi), Q_L=Q_R=I. Exactly: Z = tr(M O(phi-theta)) with M = sqrt(n) G (2x2 Gaussian),
#   Psi = sqrt(n)[tr(A O(phi)) + tr(B O(theta))] (A,B 2x2 Gaussian), f = n[c1 cos(theta+phi) - c2 cos(W phi)].
#   Pairs: Pi_skew = 2 sin(dth) sin(dph), Pi_sym = 2(1-cos dth)(1-cos dph)  -> all averages reduce to first moments.
# Predictions (see text):
#   W=1 (single outer basin): (beta n m/2) E<Pi_skew> -> -2/c2, independent of n, beta, m   [intra-basin skew = O(1)]
#                             (beta n m/2) E<Pi_sym>  -> 0
#   W=3 (three exactly tied wells in f; ties broken by the O(sqrt n) Gaussian terms): inter-basin part ~ sqrt(n),
#        i.e. normalised gap ~ n^{-1/2}, independent of beta and m.
import sys, numpy as np
from scipy.special import logsumexp
def rot_tr(G,ang):           # tr(G O(ang)), O = [[c,-s],[s,c]]
    return (G[0,0]+G[1,1])*np.cos(ang)+(G[1,0]-G[0,1])*np.sin(ang)
def run(n,beta,m,W,N,NS,c1=1.0,c2=1.0,seed=0):
    rng=np.random.default_rng(seed); th=2*np.pi*np.arange(N)/N; ph=th
    cth,sth,cph,sph=np.cos(th),np.sin(th),np.cos(ph),np.sin(ph)
    fsk=[];fsy=[]
    for _ in range(NS):
        t=rng.uniform(); G=rng.standard_normal((2,2)); A=rng.standard_normal((2,2)); B=rng.standard_normal((2,2))
        H=(np.sqrt(t*n)*rot_tr(G,ph[None,:]-th[:,None])
           +np.sqrt((1-t)*n)*(rot_tr(A,ph)[None,:]+rot_tr(B,th)[:,None])
           +n*(c1*np.cos(th[:,None]+ph[None,:])-c2*np.cos(W*ph)[None,:]))
        bH=beta*H; lin=logsumexp(bH,axis=0); om=np.exp(bH-lin[None,:]); lp=-m*lin; pi=np.exp(lp-logsumexp(lp)); w=om*pi[None,:]
        mcc=cth@w@cph; mcs=cth@w@sph; msc=sth@w@cph; mss=sth@w@sph
        ec=cth@w.sum(1); es=sth@w.sum(1); fc=w.sum(0)@cph; fs=w.sum(0)@sph
        sk=4*(mss*mcc-msc*mcs)
        sy=2*(1-(ec**2+es**2)-(fc**2+fs**2)+(mcc**2+mcs**2+msc**2+mss**2))
        fsk.append(beta*n*m/2*sk); fsy.append(beta*n*m/2*sy)
    fsk,fsy=np.array(fsk),np.array(fsy)
    return fsk.mean(),fsk.std()/np.sqrt(NS),fsy.mean(),fsy.std()/np.sqrt(NS)
if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 2048; NS=int(sys.argv[2]) if len(sys.argv)>2 else 300
    print("int_0^1 (beta n m/2) E<Pi> dt, split into skew / sym parts (t ~ U(0,1)); N=%d grid points per side, %d samples"%(N,NS))
    print("--- single outer basin (W=1): prediction skew -> -2/c2 = -2, sym -> 0")
    for (beta,m) in [(1,0.5),(4,0.5),(4,0.25)]:
        for n in [100,400,1600,6400]:
            a,ea,b,eb=run(n,beta,m,1,N,NS,seed=n)
            print("W=1 beta=%g m=%g n=%5d: skew %+.3f +- %.3f   sym %+.4f +- %.4f"%(beta,m,n,a,ea,b,eb),flush=True)
    print("--- three tied wells (W=3): prediction skew,sym ~ sqrt(n) (normalised by n: ~ n^{-1/2}), beta- and m-independent")
    for (beta,m) in [(1,0.5),(4,0.5)]:
        for n in [100,400,1600,6400]:
            a,ea,b,eb=run(n,beta,m,3,N,NS,seed=n+1)
            print("W=3 beta=%g m=%g n=%5d: skew %+.3f +- %.3f   sym %+.3f +- %.3f   | skew/sqrt(n) %+.3f  (skew+sym)/n %+.4f"%(
                beta,m,n,a,ea,b,eb,a/np.sqrt(n),(a+b)/n),flush=True)
