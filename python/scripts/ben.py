# Check: Brezis-Ekeland-Nayroles saddle (Galerkin in time) reproduces gradient flow for a nonlinear loss (pseudo-Huber), and value = 0.
import numpy as np, jax, jax.numpy as jnp, warnings
from numpy.polynomial import legendre as Lg
from scipy.integrate import solve_ivp
warnings.filterwarnings("ignore"); jax.config.update("jax_enable_x64", True)
p,n,K,T,lam,A=20,40,12,2.0,0.3,1.0
rng=np.random.default_rng(0)
X=rng.standard_normal((n,p))/np.sqrt(p); ws=rng.standard_normal(p); y=X@ws+0.5*rng.standard_normal(n); w0=np.zeros(p)
ell_p=lambda r: A*r/np.sqrt(1+r*r)                                  # pseudo-Huber l(r)=A(sqrt(1+r^2)-1)
lstar=lambda v: A-jnp.sqrt(A*A-v*v)                                 # its conjugate (1/A-strongly convex)
# Legendre basis on [0,T], quadrature
tq,wq=Lg.leggauss(80); tq=(tq+1)*T/2; wq=wq*T/2
phis=lambda t: np.array([np.sqrt((2*l+1)/T)*Lg.legval(2*t/T-1,[0]*l+[1]) for l in range(K)])
def Phi_at(tt):
    x,w=Lg.leggauss(60); x=(x+1)*tt/2; w=w*tt/2; return (phis(x)*w).sum(1)
P=phis(tq); Pint=np.array([Phi_at(t) for t in tq]).T; PT=Phi_at(T)
P,Pint,PT,wq=map(jnp.asarray,(P,Pint,PT,wq))
def unpack(x):
    i=0; a=x[i:i+p*K].reshape(p,K); i+=p*K; v2=x[i:i+n*K].reshape(n,K); i+=n*K
    v1=x[i:i+n*K].reshape(n,K); i+=n*K; rho=x[i:].reshape(p,K); return a,v2,v1,rho
nmin=(p+n)*K
def I(x):
    a,v2,v1,rho=unpack(x)
    W=w0[:,None]+a@Pint; Wd=a@P; V1=v1@P; V2=v2@P; RH=rho@P          # values at quadrature nodes
    psis=lambda V: jnp.sum(lstar(V)+V*y[:,None],0)
    integrand=(jnp.sum(V1*(X@W),0)-psis(V1)+psis(V2)+0.5*lam*jnp.sum(W*W,0)
               +jnp.sum(RH*Wd,0)+jnp.sum(V2*(X@RH),0)-0.5*lam*jnp.sum(RH*RH,0))
    WT=w0+a@PT
    return jnp.sum(integrand*wq)+0.5*jnp.sum(WT**2)-0.5*jnp.sum(w0**2)
g=jax.jit(jax.grad(I)); H=jax.jit(jax.hessian(I))
x=jnp.zeros(2*nmin)
for it in range(50):
    gr=np.asarray(g(x)); Hm=np.asarray(H(x)); dx=np.linalg.solve(Hm,-gr); t=1.0
    while np.any(np.abs(np.asarray(unpack(x+t*dx)[1]@P))>=A*0.999) or np.any(np.abs(np.asarray(unpack(x+t*dx)[2]@P))>=A*0.999): t*=0.5
    x=x+t*dx
    if np.abs(t*dx).max()<1e-12: break
Hm=np.asarray(H(x)); ev_min=np.linalg.eigvalsh(Hm[:nmin,:nmin]).min(); ev_max=np.linalg.eigvalsh(Hm[nmin:,nmin:]).max()
a,v2,v1,rho=unpack(np.asarray(x)); wT=w0+a@np.asarray(PT)
sol=solve_ivp(lambda t,w: -X.T@ell_p(X@w-y)-lam*w,[0,T],w0,rtol=1e-11,atol=1e-12)
print("Newton residual %.1e | saddle value I = %.2e (BEN: should be 0) | block margins: min %.4f, max %.4f"%(np.abs(np.asarray(g(x))).max(),float(I(x)),ev_min,-ev_max))
print("|w_BEN(T) - w_GF(T)| / |w_GF(T)| = %.2e"%(np.linalg.norm(wT-sol.y[:,-1])/np.linalg.norm(sol.y[:,-1])))
tm=T/2; wm=w0+a@np.asarray(Phi_at(tm)); sm=solve_ivp(lambda t,w: -X.T@ell_p(X@w-y)-lam*w,[0,tm],w0,rtol=1e-11,atol=1e-12)
print("at t=T/2: rel err %.2e ;  v1 = l'(Xw-y) check: rel err %.2e ; v2 = v1: %.2e ; rho = -w: %.2e"%(
   np.linalg.norm(wm-sm.y[:,-1])/np.linalg.norm(sm.y[:,-1]),
   np.linalg.norm(v1@np.asarray(phis(np.array([tm]))).ravel()-ell_p(X@wm-y))/np.linalg.norm(ell_p(X@wm-y)),
   np.linalg.norm(v1-v2)/np.linalg.norm(v1), np.linalg.norm(rho@np.asarray(phis(np.array([tm]))).ravel()+wm)/np.linalg.norm(wm)))
