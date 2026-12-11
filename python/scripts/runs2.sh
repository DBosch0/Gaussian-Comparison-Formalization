echo "=== A: drift test, correct Onsager"; python3 ben_frozen.py 3 200000 40,160 12
echo "=== A: drift test, Onsager x0.5";   ONS=0.5 python3 ben_frozen.py 3 200000 40,160 12
echo "=== C: ridge as BEN (kap=0), no sources"; KAP=0 SRCSCALE=0 python3 ben_frozen.py 3 200000 40,80,160 8
echo "=== B: K=5";  python3 ben_frozen.py 5 200000 40,80 6
