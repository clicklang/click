import re
src=open('l26.py').read(); exec(src[:src.index("for i,r in enumerate(('',")])
Q3=('int *p, int *r, int n, int *q','int32* p, int32* r, int32 n, int32* q')
R=[('eq','requires r == p;'),('rp1','requires r == p + 1;'),('p1r','requires p + 1 == r;'),('qr','requires q == p + 1; requires r == q;'),('qp','requires q == p; requires r == q + 1;'),('mix','requires p - 1 == q; requires q + n == r; requires n == 1;')]
B=[('dir','int *u = r;'),('id','int *u = id(r);'),('id1','int *u = id(r); u = u + 1;'),('adv','int *u = adv(id(r));'),('idid','int *u = id(id(r));')]
for a,r in R:
    for b,l in B: go('G_%s_%s'%(a,b),*Q3,l+' free(p); return u == 0;',r+T)
go('T_out',*Q3,'int *u = id(r); free(p); return u == 0;','requires p + 3 == r;'+T)
go('T_out2',*Q3,'int *u = id(r); free(p); return u == 0;','requires q == p + 3; requires r == q;'+T)
go('T_unr',*Q3,'int *u = id(r); free(p); return u == 0;','requires q == p + 1;'+T)
