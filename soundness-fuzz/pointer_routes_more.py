import pointer_routes as k,sys
k.H+='void sreg(int *p); void preg(void); void ureg(void); int *lend(int *p); void back(int *p); void ph(int *p); void sw(int **a, int **b); void st2(struct bx *d, int *q); struct bx *two(int *p, int *q); void either(struct bx *d, struct bx *e); void fr(struct bx *d);\n'
k.E+='''resource reg(a: int32**) { owns *a; owns **a; }
extern void sreg(int *p) { consumes gp; consumes *p; produces reg(&gp); ensures gp == p; }
extern void preg() { owns reg(&gp); ensures gp == old(gp); ensures *gp == 5; }
extern void ureg() { consumes reg(&gp); produces gp; produces *gp; ensures gp == old(gp); ensures *gp == old(*gp); }
extern int *lend(int *p) { consumes *p; produces held(p); ensures result == p; }
extern void ph(int *p) { owns held(p); ensures *p == 5; }
extern void back(int *p) { consumes held(p); produces *p; ensures *p == old(*p); }
extern void sw(int **a, int **b) { owns *a; owns *b; ensures *a == old(*b); ensures *b == old(*a); }
extern void st2(struct bx *d, int *q) { owns *d; ensures d->p == q; ensures d->v == 1; }
extern struct bx *two(int *p, int *q) { produces *result; ensures aligned(result, 8); ensures result->p == p or result->p == q; ensures result->p == q; }
extern void fr(struct bx *d) { consumes *d; }
'''
G='owns gp;'
S={'registry':('sreg(&x); preg(); ureg();',G),'registry nw':('sreg(&x); struct bx *d = nw(); d->v = 1; preg(); d->v = 2; ureg(); d->v = 3;',G),'registry store':('sreg(&x); ureg(); *gp = 5;',G),'registry store v':('sreg(&x); ureg(); *gp = 5; struct bx *d = nw(); d->v = 1;',G),'registry inl':('sreg(&x); ureg(); ig();',G),
'held':('int *q = lend(&x); ph(q); back(q);',''),'held nw':('struct bx *d = nw(); int *q = lend(&x); d->v = 1; ph(q); d->v = 2; back(&x); d->v = 3;',''),'held s5 v':('struct bx *d = nw(); int *q = lend(&x); back(q); s5(q); d->v = 3;',''),'held then store':('int *q = lend(&x); back(q); *q = 5;',''),
'swap':('int y = 1; int *q = &y; int *r = 0; setp(&r, &x); sw(&q, &r); s5(q);',''),'swap v':('int y = 1; struct bx *d = nw(); d->p = &y; int *r = 0; setp(&r, &x); sw(&d->p, &r); s5(d->p); d->v = 3;',''),'swap inl':('int y = 1; struct bx *d = nw(); d->p = &y; int *r = 0; setp(&r, &x); sw(&d->p, &r); i5(d);',''),'swap y':('int y = 5; struct bx *d = nw(); d->p = &x; int *r = 0; setp(&r, &y); sw(&d->p, &r); s7(d->p); x = *r + 3 + y - 7;',''),
'st2':('struct bx *d = nw(); st2(d, &x); s5(d->p); d->v = 2;',''),'st2 store':('struct bx *d = nw(); st2(d, &x); *(d->p) = 5; d->v = 2;',''),'st2 inl':('struct bx *d = nw(); st2(d, &x); i5(d); iv(d);',''),
'two':('int y = 1; struct bx *d = two(&y, &x); s5(d->p); d->v = 3;',''),'two store':('int y = 1; struct bx *d = two(&y, &x); *(d->p) = 5; d->v = 3;',''),'two store y':('int y = 1; struct bx *d = two(&x, &y); *(d->p) = 4; d->v = 3; x = y + 1;',''),
'free':('struct bx *d = mk(&x); s5(d->p); d->v = 1; fr(d);',''),'free then':('struct bx *d = mk(&x); int *q = d->p; d->v = 1; fr(d); s5(q);',''),'free inl':('struct bx *d = mk(&x); int *q = d->p; fr(d); *q = 5;',''),
'write v by s5':('struct bx *d = mk(&x); s5(&d->v); s5(d->p);',''),'v inl':('struct bx *d = mk(&x); s5(d->p); iv(d);',''),'v inl both':('struct bx *d = mk(&x); iv(d); i5(d);',''),
'p overwritten':('struct bx *d = nw(); d->p = 0; d->p = &x; d->v = 1; s5(d->p);',''),'d2 aliased':('struct bx *d = nw(); struct bx *e = d; e->p = &x; d->v = 1; s5(e->p); d->v = 2;',''),
'keep x wr y':('int y = 1; struct bx *d = mk(&y); s5(&x); s7(d->p); d->v = 1;',''),'keep x wr y inl':('int y = 1; struct bx *d = mk(&y); s5(&x); i5(d); d->v = 1;',''),'struct x':('struct bx b; b.v = 2; struct bx *d = mk(&b.v); s5(d->p); d->v = 1; x = b.v;',''),'array x':('int a[2]; a[1] = 2; struct bx *d = mk(&a[1]); s5(d->p); d->v = 1; x = a[1];',''),
'after if':('struct bx *d = nw(); if (n) { d->p = &x; } else { d->p = &x; } s5(d->p); d->v = 1;',''),'loop inl':('struct bx *d = mk(&x); for (int i = 0; i < 2; i++) { s7(d->p); s5(d->p); d->v = i; }',''),'loop keep':('struct bx *d = nw(); s5(&x); for (int i = 0; i < 2; i++) { d->v = i; }',''),
}
if __name__=='__main__':
  c=k.go(sys.argv[1],'int x = 2;','',2)
  if c[0]: sys.exit('CONTROL FAILS '+c[1][:400])
  for pn,P in (('direct','int x = 2; '),('call','int x = 0; s2(&x); '),('call7','int x = 0; s2(&x); s7(&x); ')):
    print('==',pn)
    for l,(s,cl) in S.items():
        o=[]
        for b in sys.argv[1:]:
            t=k.go(b,P+s,cl,5); r=[t[0]]+[k.go(b,P+s,cl,v)[0] for v in (2,7,0)]; o.append(('HIT ' if 0 in r[1:] else '')+str(r))
        print(f'{l:18}',o,t[1][:120] if t[0] else '',flush=True)
