import re
src=open('wr.py').read().split("CT={")[0]; exec(src)
I='int *id(int *x) { return x; }\n'; K='int32* id(int32* x) { ensures result == x; }\n'
A='consumes p[0..9]; consumes allocation(p, 36); ensures 0 <= result; }'
def g(n,b,sig='int *p',ks='int32* p',rq=''): run(n,I+'int f(%s) { %s }'%(sig,b),K+'int32 f(%s) { %s%s'%(ks,rq,A))
g('U_idp','int *u = id(p); free(p); return u == 0;')
g('U_idp1','int *u = id(p); u = u + 1; free(p); return u == 0;')
g('U_w','int *w = id(p) + 1; free(p); return w == 0;')
g('U_idr','int *u = id(r); free(p); return u == 0;','int *p, int *r','int32* p, int32* r','requires r == p + 1; ')
g('U_rq1','free(p); return r == 0;','int *p, int *r, int *q','int32* p, int32* r, int32* q','requires r == q + 1; requires q == p + 1; ')
g('U_rq','free(p); return r == 0;','int *p, int *r, int *q','int32* p, int32* r, int32* q','requires r == q; requires q == p + 1; ')
g('U_idp11','int *u = id(p); u = u + 1; u = u + 1; free(p); return u == 0;')
g('U_idid','int *u = id(id(p) + 1); free(p); return u == 0;')
g('U_idid2','int *u = id(id(p) + 1) + 1; free(p); return u == 0;')
g('U_idpi','int *u = id(p) + i; free(p); return u == 0;','int *p, int i','int32* p, int32 i','requires 0 <= i and i < 3; ')
g('T_end','int *u = id(p); u = u + 3; free(p); return u == 0;')
g('T_unrel','int *u = id(r) + 1; free(p); return u == 0;','int *p, int *r','int32* p, int32* r','views r[0..2]; ')
g('T_idr3','int *u = id(r); free(p); return u == 0;','int *p, int *r','int32* p, int32* r','requires r == p + 3; views r[0..1]; ')
g('T_neigh','int *u = id(r) + 1; free(p); return u == 0;','int *p, int *r','int32* p, int32* r','requires r == p + 3; views r[0..2]; ')
I=I+'int *adv(int *x) { return x + 1; }\n'; K=K+'int32* adv(int32* x) { views x[0..2]; ensures result == x + 1; }\n'
A='owns p[0..0]; consumes p[0..9]; consumes allocation(p, 36); ensures 0 <= result; }'.replace('owns p[0..0]; ','')
g('U_advid','int *u = adv(id(p)); free(p); return u == 0;')
g('U_idadv','int *u = id(adv(p)); free(p); return u == 0;')
g('U_4','int *u = id(id(id(id(p) + 1)) + 1); free(p); return u == 0;')
g('U_chain','free(p); return r == 0;','int *p, int *r, int *q, int *s','int32* p, int32* r, int32* q, int32* s','requires r == q + 1; requires q == s + 1; requires s == p; ')
g('U_chain3','free(p); return r == 0;','int *p, int *r, int *q, int *s','int32* p, int32* r, int32* q, int32* s','requires r == q + 1; requires q == s; requires s == p + 1; ')
g('T_rq3','free(p); return r == 0;','int *p, int *r, int *q','int32* p, int32* r, int32* q','views r[0..1]; requires r == q + 1; requires q == p + 2; ')
g('T_back','int *u = id(r) + 1; free(p); return u == 0;','int *p, int *r','int32* p, int32* r','views r[0..2]; requires p == r + 2; ')
g('T_idn','int *u = id(r); free(p); return u == 0;','int *p, int *r, int n','int32* p, int32* r, int32 n','views r[0..1]; requires r == p + n; requires n == 3; ')
g('T_other','int *u = id(r); free(p); return u == 0;','int *p, int *r','int32* p, int32* r','views r[0..1]; ')

for k in (3,4,5,6):
    ps=['p']+['q%d'%i for i in range(k)]
    g('chain_%d'%k,'free(p); return %s == 0;'%ps[-1],', '.join('int *'+x for x in ps),', '.join('int32* '+x for x in ps),''.join('requires %s == %s + 1; '%(ps[i+1],ps[i]) for i in range(k)).replace('+ 1','+ 0' if 0 else '+ 1'))
