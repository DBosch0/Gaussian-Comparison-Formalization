# Long-time DMFT for gradient descent with squared loss and a double-well regulariser, solved by a single forward causal pass.
#   L-rows:  z_t = zeta_t - sum_{t'<t} Gw[t,t'] u_{t'},  u_t = eta (z_t - y),            zeta ~ N(0, C_w)
#   R-rows:  w_{t+1} = w_t - eta r'(w_t) - xi_t - alpha sum_{t'<=t} Gu[t,t'] w_{t'},       xi   ~ N(0, alpha C_u)
#   Gw[t,t'] = E dw_t / d(kick on w_{t'+1}) (tangent propagation, N_r samples);  Gu deterministic (squared loss).
# Gaussian fields are generated causally by conditional sampling (pseudo-inverse; the late-time covariance is near-singular).
# Output: DMFT observables at T = 25, 50, 100, 200, M; the DMFT law of r''(w_M); the DMFT velocity g_{M-1};
# and the criterion of Prop. Scrit evaluated on the DMFT law (several sample sizes, to show the tail has converged).
import sys, numpy as np, time
from aostar import AO_star
alpha,m,a,b=8.0,6.0,3.5,4.0
eta=1.0/((np.sqrt(alpha)+2)**2+m); sy,s0=0.5,0.5
rp=lambda w: m*w-(m+a)/b*np.tanh(b*w); rpp=lambda w: m-(m+a)/np.cosh(b*w)**2; L3=0.77*b*(m+a)
def cond_sample(C,past,rng,rcond=1e-12):
    # exact empirical conditioning: the new field has empirical cross-covariances C[:t,t] with the realised past fields
    # and empirical variance C[t,t] (fresh noise orthogonalised against the past), so no sampling floor accumulates.
    N,t=past.shape
    if t==0:
        e=rng.standard_normal(N); return np.sqrt(max(C[0,0],0))*e/np.sqrt(np.mean(e*e))
    G=past.T@past/N; c=np.linalg.lstsq(G,C[:t,t],rcond=rcond)[0]; var=max(C[t,t]-c@G@c,0.0)
    e=rng.standard_normal(N); Qp,_=np.linalg.qr(past); e=e-Qp@(Qp.T@e); e=e/np.sqrt(np.mean(e*e))
    return past@c+np.sqrt(var)*e
def solve(M,N,Nr,seed=0):
    rng=np.random.default_rng(seed)
    y=sy*rng.standard_normal(N); w=np.zeros((N,M+1)); w[:,0]=s0*rng.standard_normal(N)
    zeta=np.zeros((N,M)); xi=np.zeros((N,M)); z=np.zeros((N,M)); u=np.zeros((N,M))
    Gw=np.zeros((M+1,M)); Gu=np.zeros((M,M)); DW=np.zeros((Nr,M,M+1),dtype=np.float32)
    for t in range(M):
        # responses of w_t to earlier kicks
        if t>0: Gw[t,:t]=DW[:,:t,t].mean(0)
        Cw=w[:,:t+1].T@w[:,:t+1]/N
        zeta[:,t]=cond_sample(Cw,zeta[:,:t],rng)
        z[:,t]=zeta[:,t]-u[:,:t]@Gw[t,:t]; u[:,t]=eta*(z[:,t]-y)
        Gu[t,t]=eta
        if t>0: Gu[t,:t]=-eta*(Gw[t,:t]@Gu[:t,:t])
        Cu=alpha*(u[:,:t+1].T@u[:,:t+1])/N
        xi[:,t]=cond_sample(Cu,xi[:,:t],rng)
        w[:,t+1]=w[:,t]-eta*rp(w[:,t])-xi[:,t]-alpha*(w[:,:t+1]@Gu[t,:t+1])
        # tangents: kicks s<t propagate, kick s=t starts
        if t>0:
            mem=np.einsum('rsk,k->rs',DW[:,:t,:t+1],Gu[t,:t+1].astype(np.float32))
            DW[:,:t,t+1]=(1-eta*rpp(w[:Nr,t]))[:,None].astype(np.float32)*DW[:,:t,t]-alpha*mem
        DW[:,t,t+1]=1.0
        if t%25==0: print("  t=%d"%t,flush=True)
    Gw[M,:]=DW[:,:,M].mean(0)
    return w,Gw,Gu
if __name__=="__main__":
    M=int(sys.argv[1]); N=int(sys.argv[2]); Nr=int(sys.argv[3])
    t0=time.time(); w,Gw,Gu=solve(M,N,Nr); print("solved M=%d N=%d Nr=%d in %.0fs"%(M,N,Nr,time.time()-t0),flush=True)
    for T in [25,50,100,200,M]:
        if T<=M: print("DMFT T=%3d: sign flips %.4f  mean w^2 %.4f  mean r''(w) %.4f  frac r''<0 %.4f"%(T,np.mean(w[:,T]*w[:,0]<0),np.mean(w[:,T]**2),np.mean(rpp(w[:,T])),np.mean(rpp(w[:,T])<0)),flush=True)
    g=np.sqrt(np.mean((w[:,M]-w[:,M-1])**2))/eta; print("DMFT velocity g_{%d} = %.3e"%(M-1,g))
    for T in [100,150,200,M-1]:
        if T<M: print("   g_%d = %.3e"%(T,np.sqrt(np.mean((w[:,T+1]-w[:,T])**2))/eta))
    lam=rpp(w[:,M]); delta=0.004
    for kappa in [2e-4,1e-3]:
        for Nsub in [N//16,N//4,N]:
            lam_s=np.sort(lam[:Nsub])-(L3*delta+1e-3); k=int(np.ceil((kappa+1e-4)*Nsub)); lam_s[-k:]=-a
            ao=AO_star(lam_s,alpha,ns=201)[0]; mu=0.9*ao; rho=delta*np.sqrt(kappa)
            print("criterion: kappa=(rho/delta)^2=%.0e, delta=%.3f, N=%6d samples: AO*(nu_flat)=%+.4f; need g_T0 < mu*rho = %.2e: %s"%(kappa,delta,Nsub,ao,mu*rho,"HOLDS" if (ao>0 and g<mu*rho) else "fails"),flush=True)
    np.savez('/home/claude/frac/results/dmft_long.npz',w=w[:,[T for T in [0,25,50,100,200,M-1,M] if T<=M]],Gw=Gw,Gu=Gu)
