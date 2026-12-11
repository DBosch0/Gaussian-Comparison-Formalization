# Monte Carlo check of the exact identities: 4 x 30000 samples in parallel (p=3, s=0.5, kappa=8), then aggregate.
for i in 0 1 2 3; do KAP=8 OMP_NUM_THREADS=1 python3 -c "
import sys; sys.argv=['idcheck.py','3','30000','0.5']
src=open('idcheck.py').read().replace('rng=np.random.default_rng(int(1e6*s)+p)','rng=np.random.default_rng(int(1e6*s)+p+1000*$i)')
src=src.split('def rep(')[0]+'import pickle; pickle.dump(out,open(\"idc_$i.pkl\",\"wb\"))'
exec(src)" & done; wait
python3 idagg.py
