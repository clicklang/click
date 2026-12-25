cd $S/p23; J=2 python3 h.py m7c,l28n > h.out; J=2 python3 m.py l28,l28n 0:500 > m.out
cd $S/p20; export J=2; python3 c.py l28,l28n 0:87 > ../p23/c1.out; python3 c.py l28,l28n 1000:1226 > ../p23/c2.out; python3 g.py l28,l28n 1000:1420 > ../p23/g1.out;  python3 g.py l28,l28n 2000:2232 > ../p23/g2.out; python3 d.py l28,l28n > ../p23/d.out; echo allend
