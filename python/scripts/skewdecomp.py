# Exact decomposition, any probability measure nu on pairs x=(L,R), replicas iid from nu, Lbar=<L>, Rbar=<R>:
#  <Pi_skew> = (2/sqrt(np)) tr Cov_nu(A_L, A_R) + (1/(2np)) sum_{k,l} [<C_kk,C_ll> - <C_kl,C_lk>],
#  A_L = skew(Lbar^T L)/sqrt(n), A_R = skew(Rbar^T R)/sqrt(p), C_kl = Cov_nu(L_{.k}, R_{.l}) (n x p).
import numpy as np
from rsbcheck import setup
sk=lambda A:(A-np.swapaxes(A,-1,-2))/2
for k in [2,3]:
    S=setup(k,10,12,10,seed=k); L,R=S['L'],S['R']; n,p=S['n'],S['p']; rng=np.random.default_rng(5)
    for trial in range(3):
        w=rng.dirichlet(np.ones(L.shape[0]*R.shape[0])).reshape(L.shape[0],R.shape[0])
        GL=np.einsum('aik,bil->abkl',L,L)/n; GR=np.einsum('aik,bil->abkl',R,R)/p
        direct=np.einsum('ab,cd,ackl,bdkl->',w,w,sk(GL),sk(GR))     # replicas (a,b),(c,d)
        wa=w.sum(1); wb=w.sum(0); Lb=np.einsum('a,aik->ik',wa,L); Rb=np.einsum('b,bjk->jk',wb,R)
        AL=sk(np.einsum('ik,ail->akl',Lb,L))/np.sqrt(n); AR=sk(np.einsum('jk,bjl->bkl',Rb,R))/np.sqrt(p)
        ALm=np.einsum('a,akl->kl',wa,AL); ARm=np.einsum('b,bkl->kl',wb,AR)
        cov=np.einsum('ab,akl,bkl->',w,AL-ALm,AR-ARm)
        dL=L-Lb; dR=R-Rb; C=np.einsum('ab,aik,bjl->klij',w,dL,dR)
        second=sum(np.sum(C[a,a]*C[b,b])-np.sum(C[a,b]*C[b,a]) for a in range(k) for b in range(k))/(2*n*p)
        print("k=%d trial %d: direct %.10f   formula %.10f   (cov part %.3e, second-order part %.3e)"%(k,trial,direct,2/np.sqrt(n*p)*cov+second,2/np.sqrt(n*p)*cov,second))
