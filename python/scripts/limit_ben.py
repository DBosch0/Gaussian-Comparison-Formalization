# Large-n limit of the BEN auxiliary problem with a nonlinear loss: Monte-Carlo fixed point over the per-coordinate law,
# heterogeneous bulk + secular margins in the two-sided transformed variables.
import numpy as np, sys, warnings, time
warnings.filterwarnings("ignore")
from scipy.linalg import solve_sylvester, sqrtm
from bencore import *
from Ktrans import Cmat, psd_sqrt
sy=lambda Y:(Y+Y.T)/2
def solve_limit_ben(K,alpha=2.0,M=20000,seed=0,iters=300,damp=0.3,c=1.0,verbose=False):
    b=basis(K); P,Pint,wq,G,PT=b['P'],b['Pint'],b['wq'],b['G'],b['PT']; k=2*K; I=np.eye(K); Z=np.zeros((K,K))
    sd=srcsd(K); rng=np.random.default_rng(seed)
    eps=sigeps*rng.standard_normal(M); h=rng.standard_normal((M,k)); sv=rng.standard_normal((M,K))*sd
    MW=(Pint*wq)@Pint.T; J=np.block([[G,Z],[Z,I]])
    Ah=np.eye(k)*0.3; Bh=np.eye(k)*0.3; SL=np.zeros((k,k)); SR=np.zeros((k,k)); y=np.zeros((M,k))
    for it in range(iters):
        # ---- p-side (linear): y_p=(a,rho); inputs (s_rho [K], g [k]); R=(G a, rho)
        Hp=np.block([[lam*MW+np.outer(PT,PT), I],[I,-lam*I]])+J.T@(2*c*SR)@J
        Bx=np.zeros((k,K+k)); Bx[K:,:K]=I; Bx[:,K:]=J.T@(c*np.sqrt(alpha)*Ah)
        Pi=J@(-np.linalg.solve(Hp,Bx)); var=np.r_[sd**2,np.ones(k)]
        ERR=(Pi*var)@Pi.T; ERg=Pi[:,K:]
        # ---- n-side (nonlinear, batched Newton): y=(v1,v2)
        src=c*(h@Bh.T)                                         # c B^ h
        for nt in range(30):
            V1=y[:,:K]@P; V2=y[:,K:]@P
            g1=(wq*(-lstar1(V1)-eps[:,None]))@P.T+sv; g2=(wq*(lstar1(V2)+eps[:,None]))@P.T
            gr=np.concatenate([g1,g2],1)+src+2*c*y@SL.T
            D1=np.einsum('mq,kq,lq->mkl',wq*lstar2(V1),P,P); D2=np.einsum('mq,kq,lq->mkl',wq*lstar2(V2),P,P)
            Hm=np.zeros((M,k,k)); Hm[:,:K,:K]=-D1; Hm[:,K:,K:]=D2; Hm+=2*c*SL
            dy=-np.linalg.solve(Hm,gr[:,:,None])[:,:,0]; y=y+dy
            if np.abs(dy).max()<1e-12: break
        ELL=y.T@y/M; Hinv=np.linalg.inv(Hm); ELh=-c*Hinv.mean(0)@Bh          # Stein: E[L h^T] = E[dL/dh]
        Ahn=np.real(sqrtm(ELL)); Bhn=np.real(sqrtm(ERR))
        SLn=solve_sylvester(Ahn,Ahn,sy(ERg))/np.sqrt(alpha); SRn=alpha*solve_sylvester(Bhn,Bhn,sy(ELh))
        dif=max(abs(Ahn-Ah).max(),abs(Bhn-Bh).max(),abs(SLn-SL).max(),abs(SRn-SR).max())
        Ah,Bh,SL,SR=[(1-damp)*o+damp*nw for o,nw in [(Ah,Ahn),(Bh,Bhn),(SL,SLn),(SR,SRn)]]
        if dif<1e-10: break
    return dict(K=K,k=k,Ah=Ah,Bh=Bh,SL=SL,SR=SR,KLn=ELL,KRp=ERR,ELh=ELh,ERg=ERg,y=y,h=h,Hm=Hm,Hp=Hp,J=J,G=G,dif=dif,it=it,alpha=alpha)
def margins(o,gam,eta,c=1.0,robust=False,rho_w=1.0):
    K,k,alpha=o['K'],o['k'],o['alpha']; I=np.eye(K); Z=np.zeros((K,K)); G=o['G']
    # order params at path point s: s-independent, Sigma(s)=c Sigma(0)  (Stein identity)
    oo=dict(o); oo['SL']=c*o['SL']; oo['SR']=c*o['SR']
    Hp=o['Hp']-o['J'].T@(2*o['SR'])@o['J']+o['J'].T@(2*c*c*o['SR'])@o['J']   # bulk p-side at c
    Hmu=o['Hm']-2*o['SL']+2*c*c*o['SL']                                      # per-coordinate n-side Hessians at c
    tmin=np.vstack([I,gam*I]); tmax=np.vstack([-eta*I,I])
    out={}
    for blk in ['min','max']:
        sgn=1 if blk=='min' else -1
        if blk=='min': bp=tmin.T@Hp@tmin; Pp=o['J']@tmin; bmu=Hmu[:,K:,K:]; Pn=np.vstack([Z,I])
        else: bp=-(tmax.T@Hp@tmax); Pp=o['J']@tmax; bmu=-Hmu[:,:K,:K]; Pn=np.vstack([I,Z])
        C=Cmat(K,oo,sgn,c) if c>0 else np.zeros((4*k*k,4*k*k))
        sub=slice(0,8000); x=np.concatenate([o['y'][sub],np.sqrt(alpha)*o['h'][sub]],1)           # (L_mu, sqrt(alpha) h_mu)
        Sp=np.block([[o['KRp'],c*o['ERg']],[c*o['ERg'].T,np.eye(k)]]); Fp=psd_sqrt(Sp)
        # x's second moments use c-scaled cross terms: L at path point has cross moment c*E[L h^T]; use exact factorisation:
        Sn=np.block([[o['KLn'],c*np.sqrt(alpha)*o['ELh']],[c*np.sqrt(alpha)*o['ELh'].T,alpha*np.eye(k)]])
        bulk_inf=min(np.linalg.eigvalsh(bp).min(), np.linalg.eigvalsh(bmu).min())
        blow=(1/A_)*np.eye(K)+(2*c*c*o['SL'][K:,K:] if blk=='min' else -2*c*c*o['SL'][:K,:K])   # deterministic Loewner lower bound
        def ok(mu):
            if np.linalg.eigvalsh(bp).min()<=mu or np.linalg.eigvalsh(bmu).min()<=mu*rho_w: return False
            Mp=Pp@np.linalg.inv(bp-mu*np.eye(K))@Pp.T; Wp=np.kron(Sp,Mp)
            if robust:
                Wn=np.kron(Sn,Pn@np.linalg.inv(blow-mu*np.eye(K))@Pn.T)
            else:
                Mmu=np.einsum('ij,mjk,lk->mil',Pn,np.linalg.inv(bmu[sub]-mu*rho_w*np.eye(K)),Pn)     # heterogeneous
                # E over coordinates of kron(xx^T, M_mu); cross terms with h at path point carry factor c
                xc=x.copy(); 
                Wn=np.einsum('ma,mc,mbd->abcd',xc,xc,Mmu).reshape(2*k*k,2*k*k)/len(x)
                # rescale the L-h cross blocks by c (path point) 
                Wn4=Wn.reshape(2*k,k,2*k,k); Wn4[:k,:,k:,:]*=c; Wn4[k:,:,:k,:]*=c; Wn=Wn4.reshape(2*k*k,2*k*k)
            Wt=np.block([[Wn,np.zeros((Wn.shape[0],Wp.shape[1]))],[np.zeros((Wp.shape[0],Wn.shape[1])),Wp]])
            Wh=psd_sqrt(Wt)
            if robust:
                w,V=np.linalg.eigh(C); Cm=(V*np.clip(-w,0,None))@V.T; Cmh=psd_sqrt(Cm)
                return np.linalg.eigvalsh(Cmh@Wt@Cmh).max()<1
            return np.linalg.eigvalsh(np.eye(len(Wt))+Wh@C@Wh).min()>0
        lo,hi=-5.0,min(np.linalg.eigvalsh(bp).min(),np.linalg.eigvalsh(bmu).min()/rho_w)
        if not ok(lo): out[blk]=(np.nan,bulk_inf); continue
        for _ in range(16):
            mid=(lo+hi)/2
            if ok(mid): lo=mid
            else: hi=mid
        out[blk]=(lo,bulk_inf)
    return out
if __name__=="__main__":
    K=int(sys.argv[1]) if len(sys.argv)>1 else 3; gam,eta=0.2,0.3; Xn=1+np.sqrt(2.0)
    t0=time.time(); o=solve_limit_ben(K)
    print("K=%d: MC fixed point (M=20000) converged to %.1e in %d its [%.0fs]"%(K,o['dif'],o['it'],time.time()-t0))
    worst=np.inf
    for s in [0.0,0.1,0.25,0.5,0.75,0.9,1.0]:
        c=np.sqrt(1-s); m=margins(o,gam,eta,c)
        line="  s=%.2f: min-block %.4f  max-block %.4f"%(s,m['min'][0],m['max'][0])
        # weighted criterion for the X couplings (n-side weight rho_w): need coupling^2 < t^2 rho_w
        best=[]
        for blk,cpl in [('min',gam),('max',eta)]:
            sl=-np.inf
            for rw in [2.0]:
                t=margins(o,gam,eta,c,rho_w=rw)[blk][0]
                if t>0: sl=max(sl,t*t*rw-cpl**2*s*Xn**2)
            best.append(sl)
        worst=min(worst,*best)
        print(line+"   | weighted slack incl. X-coupling: min %.4f  max %.4f"%tuple(best))
    print("  => minimum slack over s: %.4f  (positive => block-definite along the whole path in the limit)"%worst)
