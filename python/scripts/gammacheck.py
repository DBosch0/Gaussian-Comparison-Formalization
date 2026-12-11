# Off-shell identity with a matrix gamma-term. For factor maps M(L) M(L)^T = Gamma_L(L), N(R) N(R)^T = Gamma_R(R):
#   original + gamma:  Z(x) + sqrt(n) tr(Gt^T M_x^T N_x)    (Gt a k x k standard Gaussian)
#   auxiliary:         sqrt(alpha) tr(g^T R M_x) + tr(h^T L N_x)
#   D(x,y) = Cov_orig - Cov_aux = n < Gamma_L^{xy} - M_x M_y^T , Gamma_R^{xy} - N_x N_y^T >_F
# Monte Carlo check of the covariance difference for random off-shell points, with symmetric and Cholesky factors.
import numpy as np
from scipy.linalg import sqrtm
rng=np.random.default_rng(0); k=2; p=6; n=12; alpha=n/p; NS=400000
L=[rng.standard_normal((n,k))*s for s in (1.0,1.3)]; R=[rng.standard_normal((p,k))*s for s in (0.8,1.1)]
for name,fac in [("sym sqrt",lambda G:np.real(sqrtm(G))),("Cholesky",np.linalg.cholesky)]:
    M=[fac(Li.T@Li/n) for Li in L]; N=[fac(Ri.T@Ri/p) for Ri in R]
    X=rng.standard_normal((NS,n,p))/np.sqrt(p); g=rng.standard_normal((NS,p,k)); h=rng.standard_normal((NS,n,k)); Gt=rng.standard_normal((NS,k,k))
    def orig(i,j): return np.einsum('ik,sij,jk->s',L[i],X,R[j])+np.sqrt(n)*np.einsum('skl,kl->s',Gt,M[i].T@N[j])
    def aux(i,j): return np.sqrt(alpha)*np.einsum('sjk,jk->s',g,R[j]@M[i])+np.einsum('sik,ik->s',h,L[i]@N[j])
    for (x,y) in [((0,0),(1,1)),((0,0),(1,0)),((0,1),(1,1)),((0,0),(0,0))]:
        mc=np.mean(orig(*x)*orig(*y))-np.mean(aux(*x)*aux(*y))
        GL=L[x[0]].T@L[y[0]]/n; GR=R[x[1]].T@R[y[1]]/p
        th=n*np.sum((GL-M[x[0]]@M[y[0]].T)*(GR-N[x[1]]@N[y[1]].T))
        print("%-8s x=%s y=%s: MC D = %+.3f   formula = %+.3f"%(name,x,y,mc,th),flush=True)
