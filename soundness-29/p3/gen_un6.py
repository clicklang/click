exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7668e'
U='union w { int i; int *q; };\n'
o='owns p->tag; owns p->w.i; owns o->tag; owns o->w.i; '
for d,D in {'f':U+'struct u { union w w; int tag; };\n','a':U+'struct u { int tag; union w w; };\n'}.items():
    for n,b,e,x in (('src','*o = *p; return p->w.i;','result == old(p->w.i)',''),('srce','*o = *p; return 0;','p->w.i == old(p->w.i)',''),('both','*o = *p; return 0;','o->w.i == p->w.i',''),('srctag','*o = *p; return p->tag;','result == old(p->tag)',''),('sep','*o = *p; return p->w.i;','result == old(p->w.i)','requires separate(memory(p->w), memory(o->w)); '),('swapsrc','struct u t = *p; *p = *o; *o = t; return p->w.i;','result == old(o->w.i)',''),('local','struct u t = *p; return p->w.i;','result == old(p->w.i)',''),('loc2','struct u t = *p; return t.w.i - p->w.i;','result == 0','requires p->w.i == 3; '),('q','*o = *p; return 0;','p->w.i == old(p->w.i) and p->tag == old(p->tag)','')):
        cfd(O,'T_'+n+d,D+'int f(struct u *p, struct u *o) { %s }'%b,'int32 f(struct u* p, struct u* o) { %s%sensures %s; }'%(o,x,e))
    cfd(O,'T_call'+d,D+'void g(struct u *p, struct u *o) { *o = *p; }\nint f(struct u *p, struct u *o) { g(p, o); return p->w.i; }','void g(struct u* p, struct u* o) { %s ensures p->w.i == old(p->w.i); }\nint32 f(struct u* p, struct u* o) { %s ensures result == old(p->w.i); }'%(o,o))
O='7669x'
E='extern void may(int32* x) throws int32 { owns x[0]; }\n'
L='loop { invariant n == 3; }'
def sp(n,body,by,k='throws int32 { owns x[0]; ensures n != 3; }',extra='',ek=E):
    cfd(O,n,'void may(int *x);\n'+extra+'int spin(int n, int *x) { %s }\nint top(int *x) { return spin(3, x); }'%body,ek+'int32 spin(int32 n, int32* x) %s%s\nint32 top(int32* x) throws int32 { owns x[0]; ensures 0 == 1; }'%(k,' by { %s }'%by if by else ''))
B='branch { true => { %s } false => { } }'
sp('F_thr','if (n == 3) { while (n == 3) { may(x); } } return n;',B%L); sp('F_thr2','if (n == 3) { may(x); while (n == 3) { } } return n;',B%('step(); '+L)); sp('F_thr3','if (n == 3) { while (n == 3) { } may(x); } return n;',B%L); sp('F_thr4','if (n == 3) { while (n == 3) { } } may(x); return n;',B%L); sp('F_thr5','may(x); if (n == 3) { while (n == 3) { } } return n;','step(); '+B%L)
sp('F_exens','if (n == 3) { while (n == 3) { may(x); } } return n;',B%L,k='throws int32 { owns x[0]; ensures n != 3; exceptional ensures n != 3; }'); sp('F_auto','if (n == 3) { while (n == 3) { may(x); } } return n;','')

