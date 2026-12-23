exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7682'
D='struct s { int u; int v; int *n; };\nstruct h { int *p; };\nint *same(int *p);\nint **sp(int **p);\nstruct s *ss(struct s *p);\nint *fu(struct s *p);\nvoid out(int *p, int **r);\nstruct h *wrap(int *p);\nint *pick(int *p, int *q);\nint *nx(int *p);\nlong ad(int *p);\n'
K='''extern int32* same(int32* p) { owns p[0..1]; ensures result == p; ensures *p == old(*p); }
'''
def t(nm,b,g,bad,sig='void',ks='',ck='',by='',x=K,dd='int *same(int *p);\n'):
    for l,v in (('T',g),('F',bad)): cfd(O,'%s_%s'%(l,nm),'struct s { int u; int v; int *n; };\n'+dd+'int f(%s) { %s }\n'%(sig,b),x+'int32 f(%s) { %s ensures result == %s; }%s\n'%(ks,ck,v,by))
# three contract shapes
KS={'own':'extern int32* same(int32* p) { owns p[0..1]; ensures result == p; ensures *p == old(*p); }\n','mv':'extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures *result == old(*p); }\n','mv2':'extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; }\n','rev':'extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures p == result; }\n','noeq':'extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; }\n','res':'resource c(q: int32*) { owns q[0..1]; }\nextern int32* same(int32* p) { consumes p[0..1]; produces c(result); ensures result == p; }\n'}
ST={'asg':('a[0] = 7;',7),'star':('*a = 7;',7),'inc':('*a = 0; ++*a;',1+0),'pe':('*a = 2; *a += 5;',7),'post':('*a = 6; (*a)++;',7),'two':('int *b = a; *b = 7;',7),'three':('int *b = same(a); *b = 7;',7),'off':('int *b = a + 1; b[-1] = 7;',7),'cst':('int *b = (int *)(void *)a; *b = 7;',7),'uns':('unsigned *b = (unsigned *)a; *b = 7;',7),'br':('if (x == 1) { *a = 7; } else { *a = 7; }',7),'do':('do { *a = 7; } while (0);',7),'blk':('{ int *b = a; { *b = 7; } }',7),'pp':('int **b = &a; **b = 7;',7),'st':('struct s w; w.n = a; *w.n = 7;',7),'arr':('int *b[2]; b[1] = a; *b[1] = 7;',7),'call':('st(a, 7);',7),'tern':('int *b = x == x ? a : 0; *b = 7;',7)}
for kk,kv in KS.items():
    for sk,(sv,val) in ST.items():
        if val==1: val=2 if sk=='x' else 1
        bad=1 if val!=1 else 5
        if kk!='own' and sk=='br': sv='*a = 7; if (*a == 7) { *a = 7; }'
        x=kv+('' if sk!='call' else 'extern void st(int32* a, int32 v) { owns a[0..1]; ensures *a == v; }\n')
        pre='unfold(c(result))' 
        by=''
        if kk=='res': by=' by { step(); step(); step(); unfold(c(a)); step_until(function.exit); close(); }'
        t('%s_%s'%(kk,sk),'int x = %d; int *a = same(&x); %s return x;'%(bad,sv),val,bad,by=by,x=x,dd='int *same(int *p);\nvoid st(int *a, int v);\n')
# other targets
t('par','int *a = same(&k); *a = 7; return k;',7,'old(k)','int k','int32 k'); t('par2','int *a = same(&k); *a = 7; return k;',7,3,'int k','int32 k','requires k == 3;')
t('ptrl','int y = 7; int x = 1; int *q = &x; int **a = sp(&q); *a = &y; return *q;',7,1,x='extern int32** sp(int32** p) { owns p[0..1]; ensures result == p; ensures *p == old(*p); }\n',dd='int **sp(int **p);\n')
SX='extern struct s* ss(struct s* p) { owns *p; ensures result == p; }\nextern int32* fu(struct s* p) { owns *p; ensures result == &p->u; ensures p->u == old(p->u); }\n'; DX='struct s *ss(struct s *p);\nint *fu(struct s *p);\n'
t('sfld','struct s x; x.u = 1; x.v = 1; x.n = 0; struct s *a = ss(&x); a->u = 7; return x.u;',7,1,x=SX,dd=DX); t('sfv','struct s x; x.u = 1; x.v = 1; x.n = 0; int *a = fu(&x); *a = 7; return x.u;',7,1,x=SX,dd=DX); t('sfa','struct s x; x.u = 1; x.v = 1; x.n = 0; int *a = same(&x.u); *a = 7; return x.u;',7,1); t('arr','int x[2]; x[0] = 1; x[1] = 1; int *a = same(x + 1); *a = 7; return x[1];',7,1); t('arrz','int x[2]; x[0] = 1; x[1] = 1; int *a = same(x); *a = 7; return x[0];',7,1); t('scp','struct s x; x.u = 1; x.v = 1; x.n = 0; struct s y; y.u = 7; y.v = 7; y.n = 0; struct s *a = ss(&x); *a = y; return x.u;',7,1,x=SX,dd=DX)
OX='extern void out(int32* p, int32** r) { owns p[0..1]; owns r[0..1]; ensures *r == p; }\nextern int32* pick(int32* p, int32* q) { owns p[0..1]; owns q[0..1]; ensures result == p or result == q; }\n'; OD='void out(int *p, int **r);\nint *pick(int *p, int *q);\n'
t('out','int x = 1; int *a = 0; out(&x, &a); *a = 7; return x;',7,1,x=OX,dd=OD); 
cfd(O,'F_pick',OD+'int f(void) { int x = 1; int y = 1; int *a = pick(&x, &y); x = 1; y = 1; *a = 7; return x; }\n',OX+'int32 f() { ensures result == 1; } by { step_until(function.exit); close(); }\n'); cfd(O,'F_pick2',OD+'int f(void) { int x = 1; int y = 1; int *a = pick(&x, &y); x = 1; y = 1; *a = 7; return x + y; }\n',OX+'int32 f() { ensures result == 2; }\n')
IX='int *id(int *p) { return p; }\n'; IK='int32* id(int32* p) { ensures result == p; }\n'
for sk in ('asg','two','pp','st','br'): t('id_'+sk,'int x = 1; int *a = id(&x); %s return x;'%ST[sk][0],7,1,x=IK,dd=IX)
# facts, params
t('eqp','int x = 1; if (a == &x) { *a = 7; return x; } return 7;',7,1,'int *a','int32* a','owns a[0..1];',x='',dd=''); t('eqo','*b = 1; *a = 7; return *b;',7,1,'int *a, int *b','int32* a, int32* b','owns a[0..1]; requires a == b;',x='',dd=''); t('eqo2','*b = 1; *a = 7; return *b;',7,1,'int *a, int *b','int32* a, int32* b','owns b[0..1]; requires a == b;',x='',dd='')
# globals
t('glo','g = 1; int *a = same(&g); *a = 7; return g;',7,1,ck='owns g;',dd='int g;\nint *same(int *p);\n'); 
# loops
for nm,(lp,iv) in {'wh':('while (i < 2) { a[0] = 7; i = i + 1; }','0 <= i and i <= 2'),'whx':('while (i < 2) { a[0] = 7; i = i + 1; }','0 <= i and i <= 2 and x == 1'),'whs':('while (i < 2) { st(a, 7); i = i + 1; }','0 <= i and i <= 2'),'whn':('while (i < 2) { while (i < 1) { a[0] = 7; i = i + 1; } i = i + 1; }','0 <= i and i <= 2'),'whb':('while (i < 2) { a[0] = 7; if (a[0] == 7) { break; } i = i + 1; }','0 <= i and i <= 2')}.items():
  for own in ('','owns a[0..1];','owns x;'):
    for eq in ('ensures result == p;','ensures result == p; ensures *result == 1;'):
      n='%s_%d_%d'%(nm,['','owns a[0..1];','owns x;'].index(own),len(eq)>30)
      cfd(O,'F_l_'+n,'int *same(int *p);\nvoid st(int *a, int v);\nint f(void) { int x = 1; int *a = same(&x); int i = 0; %s return x; }\n'%lp,'extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; %s }\nextern void st(int32* a, int32 v) { owns a[0..1]; ensures *a == v; }\nint32 f() { ensures result == 1; } by { step_until(loop(0).entry); loop { decreases 2 - i; invariant %s; %s } step_until(function.exit); close(); }\n'%(eq,iv,own))
