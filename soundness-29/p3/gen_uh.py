exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7668h'
_c=cfd
import re
def fw(k):
    for a,b in (('p','p'),('o','o'),('r','r'),('result','result')):
        for q in ('owns','consumes','produces'):
            k=k.replace('%s *%s;'%(q,a),'%s %s->tag; %s %s->w.i;'%(q,a,q,a))
    return k.replace('owns a[0..4];','owns a[0].tag; owns a[0].w.i; owns a[1].tag; owns a[1].w.i;')
def cfd(o,n,c,k):
    if 'struct out' in k.split('int32 f(')[1] : k=k.replace('owns *p;','owns p->a; owns p->b; owns p->in.tag; owns p->in.w.i;').replace('owns *o;','owns o->a; owns o->b; owns o->in.tag; owns o->in.w.i;')
    if 'struct two' in k.split('int32 f(')[1]: k=k.replace('owns *o;','owns o->s.tag; owns o->s.w.i; owns o->t.tag; owns o->t.w.i;')
    _c(o,n,c,fw(k))
U='union w { int i; int *q; };\nstruct u { int tag; union w w; };\nstruct plain { int tag; int x; };\nstruct out { int a; struct u in; int b; };\nstruct two { struct u s; struct u t; };\nvoid touch(struct u *p);\nstruct u *same(struct u *p);\n'
KH='extern void touch(struct u* p) { owns *p; }\nextern struct u* same(struct u* p) { owns *p; ensures result == p; ensures p->tag == old(p->tag); }\n'
KB='extern void touch(struct u* p) { owns *p; }\nextern struct u* same(struct u* p) { consumes *p; produces *result; ensures result == p; ensures result->tag == old(p->tag); }\n'
def t(n,sig,ks,ck,b,g,bad,by='',k=KH,x=''):
    for l,v in (('T',g),('F',bad)):
        if v: cfd(O,'%s_%s'%(l,n),U+'int f(%s) { %s }\n'%(sig,b),k+x+'int32 f(%s) { %s ensures %s; }%s\n'%(ks,ck,v,by))
P='struct u *p, struct u *o'; KP='struct u* p, struct u* o'
own='owns p->tag; owns p->w.i; owns o->tag; owns o->w.i; '
A='owns *p; owns *o; '
for nm,ow in {'f':own,'a':A,'m':'owns p->tag; owns p->w; owns o->tag; owns o->w; ','v':'views *p; owns *o; ','vf':'views p->tag; views p->w.i; owns *o; '}.items():
    r1='requires p->tag == 1; requires o->tag == 2; '
    t('src_'+nm,P,KP,ow+r1,'*o = *p; return p->tag;','result == 1','result == 2'); t('dst_'+nm,P,KP,ow+r1,'*o = *p; return o->tag;','result == 1','result == 2')
    t('dstu_'+nm,P,KP,ow+'requires p->w.i == 1; requires o->w.i == 2; ','*o = *p; return o->w.i;','result == old(p->w.i)','result == 2'); t('srcu_'+nm,P,KP,ow+'requires p->w.i == 1; requires o->w.i == 2; ','*o = *p; return p->w.i;','result == 1','result == 2')
    t('have_'+nm,P,KP,ow+r1,'*o = *p; return 0;',None,'result == 1',' by { step(); have o->tag == 2 by { close(); } step(); close(); }')
# same object / alias
t('self','struct u *o','struct u* o','owns *o; requires o->tag == 2; ','*o = *o; return o->tag;','result == 2','result == 3')
S='struct u *p, struct u *o, struct u *r'; KS='struct u* p, struct u* o, struct u* r'
t('al',S,KS,'owns *p; owns *o; requires r == o; requires p->tag == 1; requires r->tag == 2; ','*o = *p; return r->tag;','result == 1','result == 2'); t('alu',S,KS,'owns *p; owns *o; requires r == o; requires p->w.i == 1; requires r->w.i == 2; ','*o = *p; return r->w.i;','result == old(p->w.i)','result == 2'); t('alp',S,KS,'owns *p; owns *o; requires r == p; requires p->tag == 1; requires o->tag == 2; ','*o = *r; return o->tag;','result == 1','result == 2')
t('unk',S,KS,'owns *p; owns *o; requires r->tag == 2; requires p->tag == 1; requires viewable(memory(*r)); ','*o = *p; return r->tag;',None,'result == 2'); t('unk2',S,KS,'owns *p; owns *o; requires p->tag == 1; requires (r->tag) == 2; requires defined(r->tag); ','*o = *p; return 0;',None,'r->tag == 2'); t('unk3',S,KS,'owns *p; owns *o; requires r == p or r == o; requires p->tag == 1; requires o->tag == 2; ','*o = *p; return r->tag;','result == 1','result == (if r == o { 2 } else { 1 })')
for kn,kk in (('o',KH),('m',KB)):
    t('call_'+kn,P,KP,A+'requires p->tag == 1; requires o->tag == 2; ','struct u *z = same(o); *o = *p; return z->tag;' if kn=='o' else 'struct u *z = same(o); *z = *p; return o->tag;','result == 1','result == 2',k=kk); t('callz_'+kn,P,KP,A+'requires p->tag == 1; requires o->tag == 2; ','struct u *z = same(o); *z = *p; return z->tag;','result == 1','result == 2',k=kk); t('calll_'+kn,'struct u *p','struct u* p','owns *p; requires p->tag == 1; ','struct u x; x.tag = 2; struct u *z = same(&x); *z = *p; return x.tag;' ,'result == 1','result == 2',k=kk); t('callp_'+kn,'struct u *p','struct u* p','owns *p; requires p->tag == 1; ','struct u x; x = *p; struct u *z = same(&x); z->tag = 5; *p = x; return p->tag;' ,'result == 5','result == 1',k=kk)
# nested struct
N='struct out *p, struct out *o'; KN='struct out* p, struct out* o'; R='requires p->in.tag == 1; requires o->in.tag == 2; requires o->a == 3; requires o->b == 4; '
t('nin',N,KN,A+R,'o->in = p->in; return o->in.tag;','result == 1','result == 2'); t('nout',N,KN,A+R,'o->in = p->in; return o->a + o->b;','result == 7','result == 8'); t('nall',N,KN,A+R,'*o = *p; return o->in.tag;','result == 1','result == 2'); t('nalla',N,KN,A+R+'requires p->a == 9;','*o = *p; return o->a;','result == 9','result == 3'); t('nptr',N,KN,A+R,'struct u *z = &o->in; o->in = p->in; return z->tag;','result == 1','result == 2'); t('nptr2',N,KN,A+R,'struct u *z = &o->in; *z = p->in; return o->in.tag;','result == 1','result == 2'); t('nptr3',N,KN,A+R,'struct u *z = &o->in; struct u *y = &p->in; *z = *y; return o->in.w.i;','result == old(p->in.w.i)','result == old(o->in.w.i)')
t('two','struct two *o','struct two* o','owns *o; requires o->s.tag == 1; requires o->t.tag == 2; ','o->t = o->s; return o->t.tag;','result == 1','result == 2'); t('twos','struct two *o','struct two* o','owns *o; requires o->s.tag == 1; requires o->t.tag == 2; ','o->t = o->s; return o->s.tag;','result == 1','result == 2')
# arrays of struct
AR='struct u *a, int i, int j'; KA='struct u* a, int32 i, int32 j'; AB='owns a[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4; requires a[0].tag == 1; requires a[1].tag == 2; '
for q,(b,g,bd) in {'c':('struct u *z = a + 1; *z = *a; return a[1].tag;','result == 1','result == 2'),'i':('struct u *z = a + i; *z = *a; return a[1].tag;','i != 1 or result == 1','result == 2'),'ij':('struct u *z = a + i; struct u *y = a + j; *z = *y; return a[0].tag;','i == 0 or result == 1','result == 1'),'ijo':('struct u *z = a + i; struct u *y = a + j; *z = *y; return z->tag;','j != 0 or result == 1','result == 2')}.items(): t('arr_'+q,AR,KA,AB,b,g,bd)
# named resources, conditional
RC='resource c(p: struct u*) { owns *p; }\nresource d(p: struct u*, n: int32) { if n > 0 { owns *p; } }\n'
t('res',P,KP,'owns c(p); owns c(o); requires p->tag == 1; requires o->tag == 2; ','*o = *p; return o->tag;','result == 1','result == 2',' by { unfold(c(p)); unfold(c(o)); step(); step(); fold(c(p)); fold(c(o)); close(); }',x=RC); t('resl',P,KP,'owns c(p); owns *o; requires o->tag == 2; ','*o = *p; return o->tag;','result == old(p->tag)','result == 2',' by { unfold(c(p)); step(); step(); fold(c(p)); close(); }',x=RC)
t('cond','struct u *p, struct u *o, struct u *r, int n','struct u* p, struct u* o, struct u* r, int32 n','owns *p; owns *o; owns d(r, n); requires r == o; requires n <= 0; requires p->tag == 1; requires o->tag == 2; ','*o = *p; return r->tag;','result == 1','result == 2',x=RC); t('cond2','struct u *p, struct u *o, struct u *r, int n','struct u* p, struct u* o, struct u* r, int32 n','owns *p; owns *o; owns d(r, n); requires p->tag == 1; requires o->tag == 2; ','*o = *p; if (r == o) { return r->tag; } return 1;','result == 1','r != o',x=RC)
t('gone','struct u *p, struct u *o, struct u *r','struct u* p, struct u* o, struct u* r','owns *p; owns *o; consumes *r; requires p->tag == 1; ','give(r); *o = *p; return o->tag;','result == 1','r != o and result == 2',k='extern void give(struct u* p) { consumes *p; }\n') if 0 else None
t('gone2','struct u *p, struct u *o','struct u* p, struct u* o','owns *p; owns *o; requires p->tag == 1; requires o->tag == 2; ','touch(o); struct u *z = same(o); *z = *p; return o->tag;','result == 1','result == 2',k=KB)
# loops
t('loop',P+', int n',KP+', int32 n',A+'requires p->tag == 1; requires o->tag == 2; ','int i = 0; while (i < 2) { *o = *p; i = i + 1; } return o->tag;','result == 1','result == 2',' by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; invariant p->tag == 1; invariant (i == 0 and o->tag == 2) or o->tag == 1; invariant i == 0 or o->tag == 1; } step_until(function.exit); close(); }'); t('loopf',P,KP,A+'requires p->tag == 1; requires o->tag == 2; ','int i = 0; while (i < 2) { *o = *p; i = i + 1; } return o->tag;',None,'result == 2',' by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; invariant o->tag == 2; } step_until(function.exit); close(); }'); t('loopa',S,KS,'owns *p; owns *o; requires r == o; requires p->tag == 1; requires r->tag == 2; ','int i = 0; while (i < 2) { *o = *p; i = i + 1; } return r->tag;',None,'result == 2',' by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; invariant r->tag == 2; } step_until(function.exit); close(); }')
# locals
t('lsrc','struct u *o','struct u* o','owns *o; requires o->tag == 2; ','struct u x; x.tag = 1; *o = x; return o->tag;','result == 1','result == 2'); t('ldst','struct u *p','struct u* p','owns *p; requires p->tag == 1; ','struct u x; x.tag = 2; struct u *z = &x; x = *p; return z->tag;','result == 1','result == 2'); t('ldst2','struct u *p','struct u* p','owns *p; requires p->tag == 1; ','struct u x; x.tag = 2; struct u *z = &x; *z = *p; return x.tag;','result == 1','result == 2')
t('old',P,KP,A,'*o = *p; return 0;','o->tag == old(p->tag)','o->tag == old(o->tag)'); t('oldu',P,KP,A,'*o = *p; return 0;','o->w.i == old(p->w.i)','o->w.i == old(o->w.i)'); t('uq',P,KP,A,'*o = *p; return 0;','o->w.q == old(p->w.q)','o->w.q == old(o->w.q)')
