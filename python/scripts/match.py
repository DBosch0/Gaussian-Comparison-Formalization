# Gordon |L|,|R| auxiliary vs frozen path at s=0 (BEN): stationary point near the frozen saddle, values, Hessian gap.
import sys, os, numpy as np, warnings; warnings.filterwarnings("ignore")
import jax, jax.numpy as jnp; jax.config.update("jax_enable_x64", True)
sys.argv=[sys.argv[0],"3","200000",sys.argv[1],sys.argv[2]]
src=open('ben_frozen.py').read().split("for p in [int(a)")[0]
src=src.replace("    for s in [0.0,0.5,1.0]:","    store={}\n    for s in [0.0,1.0]:").replace("        out[s]=(v,res,dG,dX,bm,L.T@L/n,R.T@R/p,cL,cR)","        out[s]=(v,res,dG,dX,bm); store[s]=(L.copy(),R.copy())")
src=src.replace("    return out\n","    return out,store,(X,eps,g,hh,sr,sv,bR)\n",1)
exec(src)
def msqrt(Km):
    w,V=jnp.linalg.eigh(Km); return (V*jnp.sqrt(jnp.clip(w,1e-14)))@V.T
for p in [int(a) for a in sys.argv[3].split(',')]:
    res=[]
    for sd in range(int(sys.argv[4])):
        o_,st,(X,eps,g,hh,sr,sv,bR)=run(p,1000+sd); n=int(alpha*p)
        Pj,wqj,HpRj=map(jnp.asarray,(P,wq,HpR))
        def Oaux(y):
            L=y[:n*k].reshape(n,k); R=y[n*k:].reshape(p,k); V1=L[:,:K]@Pj; V2=L[:,K:]@Pj
            fn_=jnp.sum((-lstar(V1,jnp)+lstar(V2,jnp)-eps[:,None]*(V1-V2))*wqj)+jnp.sum(sv*L[:,:K])
            fp_=0.5*jnp.sum((R@HpRj)*R)+jnp.sum(bR*R)
            return (jnp.trace(g.T@R@msqrt(L.T@L))+jnp.trace(hh.T@L@msqrt(R.T@R)))/np.sqrt(p)+fn_+fp_
        gfun=jax.jit(jax.grad(Oaux)); hfun=jax.jit(jax.hessian(Oaux))
        L0,R0=st[0.0]; y0=np.concatenate([L0.ravel(),R0.ravel()]); y=y0.copy()
        for it in range(30):
            gr=np.asarray(gfun(jnp.asarray(y))); Hm=np.asarray(hfun(jnp.asarray(y))); dy=np.linalg.solve(Hm,-gr); y=y+dy
            if np.abs(dy).max()<1e-11: break
        gr=np.asarray(gfun(jnp.asarray(y))); Hm=np.asarray(hfun(jnp.asarray(y)))
        Vaux=float(Oaux(jnp.asarray(y)))
        res.append(((Vaux-o_[0.0][0])/n, (Vaux-o_[1.0][0])/n, np.linalg.norm(y-y0)/np.linalg.norm(y0), np.abs(np.linalg.eigvalsh(Hm)).min(), np.abs(gr).max()))
    r=np.array(res)
    print("p=%3d (%d seeds): (V_aux - V_frozen(0))/n = %.5f +- %.5f  [predicted c* = %.5f] | (V_aux - V_original)/n = %+.5f +- %.5f | |x_aux - x_frozen|/|x_frozen| = %.3f | min|eig H_aux| = %.3f | res %.0e"%(
        p,len(r),r[:,0].mean(),r[:,0].std()/np.sqrt(len(r)),const,r[:,1].mean(),r[:,1].std()/np.sqrt(len(r)),r[:,2].mean(),r[:,3].min(),r[:,4].max()),flush=True)
