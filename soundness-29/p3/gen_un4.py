exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7668c'
UU={'s':('union w { int i; struct { int a; int b; } s; };','s.b'),'n':('struct pr { int a; int b; };\nunion w { int i; struct pr s; };','s.b'),'a':('union w { int i; int a[2]; };','a[1]'),'c':('union w { char c; int i; };','i'),'sh':('union w { short c; int i; };','i'),'q':('union w { int i; int *q; };','q'),'l':('union w { int i; long q; };','q')}
for k,(u,hi) in UU.items():
    D=u+'\nstruct u { int tag; union w w; };\n'; lo='c' if k in('c','sh') else 'i'
    o='owns p->tag; owns p->w.%s; owns o->tag; owns o->w.%s; '%(lo,lo)
    G='void g(struct u *p, struct u *o) { *o = *p; }\n'; GK='void g(struct u* p, struct u* o) { %s ensures o->tag == old(p->tag); }\n'%o
    cfd(O,'T_g'+k,D+G,GK)
    # caller keeps the high part
    cfd(O,'F_keep'+k,D+G+'int f(struct u *p, struct u *o) { g(p, o); return 0; }',GK+'int32 f(struct u* p, struct u* o) { %s owns o->w.%s; ensures o->w.%s == old(o->w.%s); }'%(('owns p->tag; owns p->w.%s; owns o->tag; '%lo),hi,hi,hi))
    cfd(O,'F_keepb'+k,D+G+'int f(struct u *p, struct u *o) { g(p, o); return 0; }',GK+'int32 f(struct u* p, struct u* o) { %s owns o->w.%s; ensures o->w.%s == old(o->w.%s); }'%(o,hi,hi,hi))
    cfd(O,'F_in'+k,D+'int f(struct u *p, struct u *o) { *o = *p; return 0; }','int32 f(struct u* p, struct u* o) { %s owns o->w.%s; ensures o->w.%s == old(o->w.%s); }'%(o,hi,hi,hi))
    cfd(O,'F_view'+k,D+'int f(struct u *p, struct u *o) { *o = *p; return 0; }','int32 f(struct u* p, struct u* o) { %s views o->w.%s; ensures 0 == 0; }'%(o,hi))
    # raw pointer to the other half
    cfd(O,'F_raw'+k,D+'int f(struct u *p, struct u *o, int *r) { *o = *p; return *r; }','int32 f(struct u* p, struct u* o, int32* r) { %s views *r; ensures result == old(*r); }'%o)
    cfd(O,'F_rawc'+k,D+'int f(struct u *p, struct u *o, int *r) { *o = *p; return *r; }\nint t(void) { struct u a; struct u b; int *r = (int *)&b.w + 1; return f(&a, &b, r); }','int32 f(struct u* p, struct u* o, int32* r) { %s views *r; ensures result == old(*r); }\nint32 t() { ensures 0 == 0; }'%o)
