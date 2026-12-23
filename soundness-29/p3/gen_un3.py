exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7668b'
U='union w { int i; int *q; };\n'
DS={'a':U+'struct u { int tag; union w w; };\n','z':U+'struct u { int tag; union w w; int z; };\n','f':U+'struct u { union w w; int tag; };\n','n':U+'struct v { int k; union w w; };\nstruct u { int tag; struct v s; };\n'}
def pr(d,x,ptr=False):
    b='%s->s'%x if d=='n' else x
    s='owns %s->tag; '%x+('owns %s->s.k; owns %s->s.w.i; '%(x,x) if d=='n' else 'owns %s->w.i; '%x)+('owns %s->z; '%x if d=='z' else '')
    return s
def m(d,x): return x+('->s.w.i' if d=='n' else '->w.i')
def g(n,d,body,neww,old,sig='',ks='',ow=None,rq='',by='',pre='',prek='',ret='int',kr='int32',ps='struct u *p, struct u *o'):
    ps2=ps.replace('u *','u* ')
    for l,e in (('T',neww),('F',old)):
        cfd(O,'%s_%s%s'%(l,n,d),DS[d]+pre+'int f(%s) { %s }'%(ps+sig,body),prek+'int32 f(%s) { %s%s ensures result == %s; }%s'%(ps2+ks,pr(d,'p')+pr(d,'o') if ow is None else ow,rq,e,by))
for d in DS:
    P='old(%s)'%m(d,'p'); Q='old(%s)'%m(d,'o'); R='return %s;'%m(d,'o')
    g('plain',d,'*o = *p; '+R,P,Q); g('ptr',d,'int *q = &%s; *o = *p; return *q;'%m(d,'o'),P,Q); g('ptrb',d,'int *q = &%s; int k = *q; *o = *p; return *q;'%m(d,'o'),P,Q)
    g('tern',d,'*o = c ? *p : *o; '+R,P,Q,', int c',', int32 c',rq='requires c != 0;'); g('local',d,'struct u t; t = *o; t = *p; return %s;'%m(d,'t').replace('->','.',1),P,Q); g('chain',d,'struct u t = *p; *o = t; '+R,P,Q)
    g('swap',d,'struct u t = *p; *p = *o; *o = t; '+R,P,Q); g('swapp',d,'struct u t = *p; *p = *o; *o = t; return %s;'%m(d,'p'),Q,P); g('tag',d,'*o = *p; return o->tag;','old(p->tag)','old(o->tag)')
    g('back',d,'struct u t = *o; *o = *p; *o = t; '+R,Q,P); g('src',d,'*o = *p; return %s;'%m(d,'p'),P,Q); g('call',d,'*o = *p; h(p); '+R,P,Q,pre='void h(struct u *p) { p->tag = 0; }\n',prek='void h(struct u* p) { owns p->tag; }\n')
    g('at',d,'*o = *p; *o = *o; '+R,P,Q); g('branch',d,'if (c) { *o = *p; } '+R,P,Q,', int c',', int32 c',rq='requires c == 1;'); g('loop',d,'int i = 0; while (i < 2) { *o = *p; i = i + 1; } '+R,P,Q); 
    g('cast',d,'char *k = (char *)o; *o = *p; int *q = (int *)(k + %d); return *q;'%({'a':8,'z':8,'f':0,'n':16}[d]),P,Q); g('memcpy',d,'__builtin_memcpy(o, p, sizeof *o); '+R,P,Q)
    A='struct u *a, int i, int j'
    if d!='n':
        OA='owns a[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4;'; AP='struct u *p = &a[j]; struct u *o = &a[i]; '
        g('arr',d,AP+'*o = *p; return o->w.i;','old(a[j].w.i)','old(a[i].w.i)',ow=OA,ps=A,rq=' requires i != j;'); g('arr2',d,AP+'*o = *p; return a[i].w.i;','old(a[j].w.i)','old(a[i].w.i)',ow=OA,ps=A,rq=' requires i != j;')
        g('arrk',d,AP+'*o = *p; return a[k].w.i;','old(a[j].w.i)','old(a[k].w.i)',', int k',', int32 k',ow=OA,ps=A,rq=' requires i != j; requires k == i;'); g('arrk3',d,AP+'*o = *p; return a[k].w.i;','old(a[k].w.i)','7',', int k',', int32 k',ow=OA,ps=A,rq=' requires 0 <= k and k < 4; requires k != i;')
        g('arr0',d,'struct u *o = &a[i]; *o = *(a + 1); return a[0].w.i;','old(a[1].w.i)','old(a[0].w.i)',ow=OA,ps=A,rq=' requires i == 0;'); g('arr1',d,'struct u *p = &a[j]; *a = *p; return a[i].w.i;','old(a[j].w.i)','old(a[i].w.i)',ow=OA,ps=A,rq=' requires i == 0;')
        g('arrl',d,'struct u *p = a; int n = 1; while (n < 4) { struct u *o = &a[n]; *o = *p; n = n + 1; } return a[i].w.i;','old(a[0].w.i)','old(a[i].w.i)',ow=OA,ps=A,rq=' requires 1 <= i;',by=' by { step(); step(); loop { decreases 4 - n; invariant 1 <= n and n <= 4; invariant a[0].w.i == old(a[0].w.i); invariant forall(m: int32) { (1 <= m and m < n) implies a[m].w.i == old(a[0].w.i) }; } step(); close(); }')
