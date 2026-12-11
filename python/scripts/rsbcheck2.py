from rsbcheck import check
for (beta,m,t) in [(1.0,0.3,0.7)]:
    r=check(2,10,12,10,beta,m,t,16000,seed=0)
    print("k=2 beta=%.1f m=%.1f t=%.1f NS=16000: E[F']=%.5f  E[RHS]=%.5f  diff=%.5f+-%.5f (%.1f sigma) | sym %.5f skew %.5f"%(beta,m,t,r[0],r[1],r[2],r[3],abs(r[2])/r[3],r[4],r[5]),flush=True)
