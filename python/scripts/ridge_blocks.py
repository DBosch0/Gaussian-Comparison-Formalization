# SVD reduction of the frozen-path Hessian K_s: K_s ~= (+)_k K_s(sigma_k) (+) A_{n,s}^{(n-p)}; elementary gap + M_s(0)=M_0 checks.
import sys, numpy as np, warnings; warnings.filterwarnings("ignore")
creg_in=float(sys.argv[1]); pp=int(sys.argv[2]) if len(sys.argv)>2 else 40
sys.argv=[sys.argv[0],str(pp),str(creg_in),"1"]
src=open('guerra2.py').read().split("def Om_s")[0]; exec(src)
from numpy.linalg import eigvals, inv, norm, eigvalsh
k=2*K
ALs=lambda s: Hn_-(1-s)*Pp                     # L-row block (x coords: [r,u])
APs=lambda s: Hp_-(1-s)*alpha*Jm.T@Pn@Jm         # x_p-row block ([a,z])
def Ks(s,sg): return np.block([[ALs(s),np.sqrt(s)*sg*Jm],[np.sqrt(s)*sg*Jm.T,APs(s)]])
gmin=lambda M: np.min(np.abs(eigvalsh((M+M.T)/2)))
# 1) exactness of the reduction: finite-n spectrum vs union of blocks
rng=np.random.default_rng(100); ws=rng.standard_normal(p); eps=rng.standard_normal(n); X=rng.standard_normal((n,p))/np.sqrt(p)
sv=np.linalg.svd(X,compute_uv=False)
import jax, jax.numpy as jnp
def Om_quad(x,s,X):
    L,R,_,_=LR(x,jnp.zeros(p)); O=0.5*jnp.trace(L@Pp@L.T)+0.5*alpha*jnp.trace(R@Pn@R.T)
    dat=(jnp.zeros(p),jnp.zeros(n),X,None,None,None,jnp.zeros((p,K)),jnp.zeros((n,K)))
    return jnp.sqrt(s)*jnp.trace(L.T@X@R)+f(x,dat)-(1-s)*O
for s in [0.0,0.5,1.0]:
    H=np.asarray(jax.hessian(Om_quad)(jnp.zeros(dim),s,jnp.asarray(X)))
    ev=np.sort(eigvalsh(H)); eb=np.sort(np.concatenate([eigvalsh(Ks(s,x)) for x in sv]+[eigvalsh(ALs(s))]*(n-p)))
    print("s=%.1f  max|spec(K_s) - union of blocks| = %.1e   gap %.4f"%(s,np.abs(ev-eb).max(),np.abs(ev).min()))
# 2) deterministic bound for ALL X: g*(s)=inf_{sigma>=0} gap(K_s(sigma)); MP edge z+(s)=min over supp U {0}
a_,b_=np.sqrt(alpha)-1,np.sqrt(alpha)+1
sig_all=np.concatenate([np.linspace(0,10,4001),np.geomspace(10,1e4,400)]); sig_mp=np.linspace(a_,b_,4001)
print("s     g*(s)=inf_{sigma>=0}  argmin   z+(s)=min_{supp MP U{0}}   argmin")
for s in np.linspace(0,1,11):
    ga=np.array([gmin(Ks(s,x)) for x in sig_all]); gm=np.array([gmin(Ks(s,x)) for x in sig_mp]); g0=gmin(ALs(s))
    zp=min(gm.min(),g0); am=sig_mp[gm.argmin()] if gm.min()<g0 else 0.0
    print("%.1f   %.4f              %.3f    %.4f                     %.3f"%(s,ga.min(),sig_all[ga.argmin()],zp,am))
# 3) M_s(0)=M_0: MP average of block inverses, L-row and x_p-row parts
x_,w_=np.polynomial.legendre.leggauss(400); lam_=( (x_+1)/2*(b_**2-a_**2)+a_**2 ); wl=w_*(b_**2-a_**2)/2
y=1/alpha; rho=np.sqrt((b_**2-lam_)*(lam_-a_**2))/(2*np.pi*y*lam_*alpha)   # density of sigma^2 for X^T X (weight 1, p rows)
wl=wl*rho; print("MP weight check:",wl.sum())
def Mavg(s):
    ML=np.zeros((k,k)); MP=np.zeros((k,k))
    for l_,w in zip(lam_,wl):
        Ki=inv(Ks(s,np.sqrt(l_))); ML+=w*Ki[:k,:k]/alpha; MP+=w*Ki[k:,k:]
    ML+=(1-1/alpha)*inv(ALs(s)); return ML,MP
M0L,M0P=Mavg(1.0)
for s in [0.0,0.25,0.5,0.75,1.0]:
    ML,MP=Mavg(s); print("s=%.2f  |M_s,L - M_1,L| = %.1e  |M_s,p - M_1,p| = %.1e"%(s,norm(ML-M0L),norm(MP-M0P)))
print("consistency with s=0 responses:  |M_L - Pn| = %.1e   |J M_p J^T - Pp| = %.1e"%(norm(M0L-Pn),norm(Jm@M0P@Jm.T-Pp)))
