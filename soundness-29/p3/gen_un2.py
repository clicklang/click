exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7668'; D='union w { int i; int *q; };\nstruct u { int tag; union w w; int z; };\nstruct o { struct u s; int y; };\n'
OW='requires separate(memory(p->w), memory(o->w)); ' if 0 else ''
own=lambda *v: ''.join('owns %s->tag; owns %s->w.i; owns %s->z; '%(x,x,x) for x in v)
def g(n,body,neww,old='old(o->w.i)',sig='struct u *p, struct u *o',ks='struct u* p, struct u* o',ow=None,rq='',by=''):
    for l,e in (('T',neww),('F',old)):
        cfd(O,'%s_%s'%(l,n),D+'int f(%s) { %s }'%(sig,body),'int32 f(%s) { %s%s ensures result == %s; }%s'%(ks,own('p','o') if ow is None else ow,rq,e,by))
R='return o->w.i;'; P='old(p->w.i)'
g('plain','*o = *p; '+R,P); g('ptr','int *q = &o->w.i; *o = *p; return *q;',P); g('ptrb','int *q = &o->w.i; int k = *q; *o = *p; return *q;',P); g('ternary','*o = c ? *p : *o; return o->w.i;',P,sig='struct u *p, struct u *o, int c',ks='struct u* p, struct u* o, int32 c',rq='requires c != 0;')
g('chain','struct u t = *p; *o = t; '+R,P); g('local','struct u t; t = *o; t = *p; return t.w.i;',P); g('twice','*o = *p; o->w.i = 5; *o = *p; '+R,P,old='5');
g('swap','struct u t = *p; *p = *o; *o = t; '+R,P); g('keepp','*o = *p; o->w.i = 5; return p->w.i;',P,old='5'); g('tag','*o = *p; return o->z;','old(p->z)',old='old(o->z)'); g('un','o->w = p->w; '+R,P)
AR='struct u *a, int i, int j'; KA='struct u* a, int32 i, int32 j'; OA='owns a[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4;'
g('arr','a[i] = a[j]; return a[i].w.i;','old(a[j].w.i)',old='old(a[i].w.i)',sig=AR,ks=KA,ow=OA,rq=' requires i != j;'); g('arrptr','int *q = &a[i].w.i; a[i] = a[j]; return *q;','old(a[j].w.i)',old='old(a[i].w.i)',sig=AR,ks=KA,ow=OA,rq=' requires i != j;'); g('arrk','a[i] = a[j]; return a[k].w.i;','old(a[k].w.i)',old='7',sig=AR+', int k',ks=KA+', int32 k',ow=OA,rq=' requires 0 <= k and k < 4; requires k != i;')
g('arrk2','a[i] = a[j]; return a[k].w.i;','old(a[j].w.i)',old='old(a[k].w.i)',sig=AR+', int k',ks=KA+', int32 k',ow=OA,rq=' requires i != j; requires k == i; requires 0 <= k and k < 4;')
g('arr0','a[0] = a[1]; return a[i].w.i;','old(a[1].w.i)',old='old(a[i].w.i)',sig=AR,ks=KA,ow=OA,rq=' requires i == 0;'); g('arri0','a[i] = a[1]; return a[0].w.i;','old(a[1].w.i)',old='old(a[0].w.i)',sig=AR,ks=KA,ow=OA,rq=' requires i == 0;'); g('loc4','struct u b[4]; b[0] = a[0]; b[1] = a[1]; b[2] = a[2]; b[3] = a[3]; b[i] = a[j]; return b[i].w.i;','old(a[j].w.i)',old='old(a[i].w.i)',sig=AR,ks=KA,ow=OA)
g('loc42','struct u b[4]; b[0] = a[0]; b[1] = a[1]; b[2] = a[2]; b[3] = a[3]; b[i] = a[j]; return b[0].w.i;','old(a[j].w.i)',old='old(a[0].w.i)',sig=AR,ks=KA,ow=OA,rq=' requires i == 0;')
for l,v in (('F','old(a[k].w.i)'),('T','old(a[0].w.i)')):
    cfd(O,l+'_loop',D+'int f(struct u *a, int k) { int i = 1; while (i < 4) { a[i] = a[0]; i = i + 1; } return a[k].w.i; }','int32 f(struct u* a, int32 k) { owns a[0..4]; requires 1 <= k and k < 4; ensures result == %s; } by { step(); loop { decreases 4 - i; invariant 1 <= i and i <= 4; invariant a[0].w.i == old(a[0].w.i); invariant %s; } step(); close(); }'%(v,'a[k].w.i == old(a[k].w.i)' if l=='F' else 'forall(m: int32) { (1 <= m and m < i) implies a[m].w.i == old(a[0].w.i) }'))
g('inner','struct o t; t.s = *o; t.y = 1; t.s = *p; return t.s.w.i;',P); g('call','*o = mk(p); '+R,P)
for l in 'TF':
    p='/tmp/claude-0/s/559362094638/scratchpad/p3/7668/%s_call/'%l; c=open(p+'p.c').read().replace('int f(','struct u mk(struct u *p) { return *p; }\nint f('); open(p+'p.c','w').write(c); k=open(p+'p.click').read().replace('int32 f(','struct u mk(struct u* p) { views p->tag; views p->w.i; views p->z; ensures result.w.i == p->w.i; }\nint32 f('); open(p+'p.click','w').write(k)
g('other','*o = *p; return *r;','old(*r)',old='7',sig='struct u *p, struct u *o, int *r',ks='struct u* p, struct u* o, int32* r',ow=own('p','o')+'views *r;'); g('self','*o = *o; '+R,'old(o->w.i)',old='7')
