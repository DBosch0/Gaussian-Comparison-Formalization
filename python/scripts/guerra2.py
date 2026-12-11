# Frozen-order-parameter interpolation for ridge: Hessian = Kronecker part; V(1)-V(0) = explicit constant + second-order remainder.
import sys, numpy as np, jax, jax.numpy as jnp, warnings
warnings.filterwarnings("ignore"); jax.config.update("jax_enable_x64", True)
pp,creg_in,nseed_=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
sys.argv=[sys.argv[0],str(pp),str(2*pp),"3",str(creg_in),"0"]
exec(open('galerkin.py').read().split("svals=[1.0")[0])
from limit import solve_limit
from scipy.linalg import sqrtm
alpha=n/p; o=solve_limit(K,alpha,creg,iters=20000); I_=np.eye(K); Z_=np.zeros((K,K))
Hn_=np.block([[creg*I_,-I_],[-I_,-(eta+creg)*I_]]); Hp_=np.block([[phi*np.outer(PhiT,PhiT)+creg*G.T@G, I_+lam*G.T],[I_+lam*G,-(2*D+creg)*I_]])
Jm=np.block([[Z_,I_],[G,Z_]])
Pn=np.linalg.inv(Hn_+2*o['SL']); Pp=Jm@np.linalg.inv(Hp_+Jm.T@(2*o['SR'])@Jm)@Jm.T
QL,QR=o['KLn'],o['KRp']; AhQ=np.real(sqrtm(QL)); BhQ=np.real(sqrtm(QR))
const=0.5*(np.trace(Pp@QL)+np.trace(Pn@QR))           # predicted (V(1)-V(0))/n
def Om_s(x,s,dat):
    ws,eps,X,Gam,g,hh,s1,s2=dat; L,R,_,_=LR(x,ws)
    Z=jnp.trace(L.T@X@R); Pt=np.sqrt(alpha)*jnp.trace(g.T@R@AhQ)+jnp.trace(hh.T@L@BhQ)
    O=0.5*jnp.trace(L@Pp@L.T)+0.5*alpha*jnp.trace(R@Pn@R.T)
    return jnp.sqrt(s)*Z+jnp.sqrt(1-s)*Pt+f(x,dat)-(1-s)*O
grd=jax.jit(jax.grad(Om_s))
_hvp=jax.jit(jax.vmap(lambda v,x,s,dat: jax.jvp(lambda y: jax.grad(Om_s)(y,s,dat),(x,),(v,))[1],in_axes=(0,None,None,None)))
def hess(x,s,dat,ch=128):
    E=np.eye(dim); return np.vstack([np.asarray(_hvp(jnp.asarray(E[i:i+ch]),x,s,dat)) for i in range(0,dim,ch)])
def Oterm(x,ws):
    L,R,_,_=LR(x,ws); return 0.5*jnp.trace(L@Pp@L.T)+0.5*alpha*jnp.trace(R@Pn@R.T)
_ho=jax.jit(jax.vmap(lambda v: jax.jvp(lambda y: jax.grad(Oterm)(y,jnp.zeros(p)),(jnp.zeros(dim),),(v,))[1]))
HO=np.vstack([np.asarray(_ho(jnp.asarray(np.eye(dim)[i:i+128]))) for i in range(0,dim,128)])
rows=[]
for sd in range(nseed_):
    rng=np.random.default_rng(100+sd)
    ws=rng.standard_normal(p); eps=sig*rng.standard_normal(n); X=rng.standard_normal((n,p))/np.sqrt(p)
    Gam=np.zeros((2*K,2*K)); g=rng.standard_normal((p,2*K)); hh=rng.standard_normal((n,2*K)); s1=rng.standard_normal((p,K)); s2=rng.standard_normal((n,K))
    dat=tuple(map(jnp.asarray,(ws,eps,X,Gam,g,hh,s1,s2))); x0=jnp.zeros(dim)
    V={}; dev={}; gapv={}
    H0=np.asarray(hess(x0,0.0,dat)); H1=np.asarray(hess(x0,1.0,dat))
    for s in [0.0,0.5,1.0]:
        H=H0+(H1-H0-HO)*np.sqrt(s)+HO*s   # H_s = H_f+sqrt(s)H_Z-(1-s)H_O
        gr=np.asarray(grd(x0,s,dat)); x=np.linalg.solve(H,-gr)
        V[s]=float(Om_s(jnp.asarray(x),s,dat)); L,R,_,_=LR(jnp.asarray(x),dat[0]); L=np.asarray(L); R=np.asarray(R)
        dev[s]=max(np.abs(L.T@L/n-QL).max()/np.abs(QL).max(),np.abs(R.T@R/p-QR).max()/np.abs(QR).max())
        gapv[s]=np.min(np.abs(np.linalg.eigvalsh(H)))
    rows.append(((V[1.0]-V[0.0])/n,dev[0.0],dev[0.5],dev[1.0],gapv[0.0],gapv[0.5],gapv[1.0]))
r=np.array(rows)
print("p=%3d creg=%g (%d seeds): (V(1)-V(0))/n = %.5f +- %.5f  vs predicted constant %.5f | rel. Gram deviation from Q at s=0,.5,1: %.3f %.3f %.3f | min|eig H_s| s=0,.5,1: %.3f %.3f %.3f"%(
    p,creg,len(r),r[:,0].mean(),r[:,0].std()/np.sqrt(len(r)),const,*r[:,1:4].mean(0),*r[:,4:7].mean(0)))
