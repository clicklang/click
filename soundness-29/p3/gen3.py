import os
def a(pr,n,k,c=None):
    d=pr+'/'+n; os.makedirs(d,exist_ok=True); open(d+'/p.click','w').write(k)
    if c: open(d+'/p.c','w').write(c)
PRE='''spec enum Tag { Zero, One, }
spec enum Tree { Leaf, Node(int32, Tree) }
function flag(t: Tag) -> Bool { match t { Tag::Zero => false, Tag::One => true, } }
function ix(t: Tag) -> int32 { match t { Tag::Zero => 0, Tag::One => 1, } }
function id32(x: int32) -> int32 { x }
function big(x: int32) -> Integer { to_integer(x) }
function pick(p: int32*, x: int32) -> Bool { p[x] == 0 }
'''
PAR='pp: int32**, p: int32*, q: int32*, s: struct_, z: Bool, k: int32, bs: List<Bool>, xs: List<int32>, ps: List<int32*>, ys: List<int32>'.replace('s: struct_, ','')
ARG='pp, p, q, z, k, bs, xs, ps'
E={'int32':['[pp[i]] == [q]','[p + i] == [q]','[p] ++ [pp[i]] == [p, q]','[i] == [k]','[id32(i)] ++ [k] == [k, k]','[big(i)] == [3]','[(i as uint8)] == [3u8]','[(i as int64)] == [k as int64]','[&p[i]] == [q]','[&pp[i][1]] == [q]','[pp[i][0]] == [k]','[if i == 0 { p } else { q }] == [q]','[if i == 0 { 1 } else { 2 }] == [k]','[pick(p, i)] == [z]','[(pp[i] as uint64)] == [(q as uint64)]','[p[i]] == [k]','[Tree::Node(i, Tree::Leaf)] == [Tree::Node(k, Tree::Leaf)]','[(p[i] as int64)] == [k as int64]','[flag(if i == 0 { Tag::Zero } else { Tag::One })] == [z]','p[0..i] == [k]','p[i..i + 1] == [k]','p[0..1] ++ [i] == [k, k]','pp[i][0..1] == [k]','pp[0..1] == [pp[i]]','[(i as uint16)] == [(k as uint16)]','[(i as int8)] == [(k as int8)]','List::Cons(i, xs) == ys','xs == List::Cons(i, List::Nil)','List::Cons(pp[i], ps) == ps','count(xs, i) == 0','[pp[i], pp[k]] == [q, q]'],
'uint64':['[i] == [(q as uint64)]'],'uint32':['[i] == [i]','[(i as uint64)] == [(q as uint64)]'],'uint8':['[i] == [(k as uint8)]','[(i as int32)] == [k]'],
'Bool':['[i] == [z]','[if i { p } else { q }] == [q]','(if i { p } else { q }) == q','i implies z'],
'Integer':['[i] == [to_integer(k)]','i == to_integer(k)','[to_integer(k) + i] == [3]','[i, 1] == [1, 1]'],
'int32*':['[r[0]] == [k]','[p] ++ [r] == [p, q]','[r + 1] == [q]','[r == p] == [z]','[(r as uint64)] == [(q as uint64)]','[pick(r, 0)] == [z]','[if z { r } else { p }] == [q]','r[0..1] == [k]','r[0..2] == p[0..2]','List::Cons(r, ps) == ps','[&r[1]] == [q]'],
'int32**':['[r[0]] == [q]','[r[0][0]] == [k]','[r] == [pp]','r[0..1] == [q]','[(r[0] as uint64)] == [(q as uint64)]'],
'Tag':['[t] == [Tag::Zero]','[ix(t)] == [k]','[pp[ix(t)]] == [q]','[match t { Tag::Zero => p, Tag::One => q }] == [q]','[match t { Tag::Zero => 1, Tag::One => 2 }] == [k]','[p + ix(t)] == [q]','[to_integer(ix(t))] == [3]','[p[ix(t)]] == [k]','[if flag(t) { p } else { q }] == [q]','p[0..ix(t)] == [k]','[(ix(t) as int64)] == [k as int64]','[k] ++ [ix(t)] ++ [k] == [k, k, k]','[Tree::Node(ix(t), Tree::Leaf)] == [Tree::Leaf]','[big(ix(t))] == [3]']}
V={'int32*':'r','int32**':'r','Tag':'t','List<int32>':'s'}
i=0
for ty,l in E.items():
    v=V.get(ty,'i')
    for e in l:
        i+=1; n='%s%02d'%(ty.replace('*','P').replace('<','').replace('>',''),i)
        ex='exists (%s: %s) { %s }'%(v,ty,e); fa='forall (%s: %s) { %s }'%(v,ty,e)
        a('7610s','F_'+n,PRE+'theorem x(%s) {\n requires %s;\n ensures %s by { let w0 = obtain(%s); intro() { close(); } }\n}\n'%(PAR,ex,fa,ex))
        a('7610s','T_'+n,PRE+'theorem x(%s, w1: %s) {\n requires %s;\n ensures %s by { instantiate(%s, w1); witness(w1); close(); }\n}\n'%(PAR,ty,fa,ex,fa))
        open('7610s/F_%s/e'%n,'w').write(e); open('7610s/T_%s/e'%n,'w').write(e)
C='struct S { int m[2][4]; int t[4]; int n; int *ptr; struct { int u; } in; }; struct N { int v; struct N *nx; };\nint f(void) { return 0; }\n'
FN='function g32(x: int32) -> int32 { x }\nfunction pr(x: int32) -> Bool { x == 0 }\nfunction rd(p: int32*) -> int32 { *p }\nspec enum O { N, S(int32) }\nfunction un(o: O) -> int32 { match o { O::N => 0, O::S(v) => v } }\n'
W=['%s == 0','not (%s == 0)','%s + 1 == 1','-%s == 0','%s < 3','(%s as int64) == 0i64','(%s as uint8) == 0u8','to_integer(%s) == 0','g32(%s) == 0','pr(%s)','[%s] == [0]','len([%s]) == 1','[1] ++ [%s] == [1, 0]','(if %s == 0 { 1 } else { 2 }) == 1','(if k == 0 { %s } else { 2 }) == 1','(let w = %s; w) == 0','(let w = %s; 0) == 0','exists (j: int32) { %s == j }','forall (j: int32) { %s <= 3 }','forall (j: int32) { 0 <= j and j < 2 implies o[j] == %s }','k == 0 implies %s == 0','k == 0 or %s == 0','o[%s] == 0','&o[%s] == o','o + %s == o','&s->m[%s][1] == o','s->m[%s][1] == 0','s->m[1][%s] == 0','s->t[%s] == 0','&s->t[%s] == o','un(O::S(%s)) == 0','O::S(%s) == O::S(0)','(match O::S(%s) { O::N => 0, O::S(v) => v }) == 0','(match O::S(0) { O::N => %s, O::S(v) => v }) == 0','(%s & 1) == 0','(%s << 1) == 0','(%s / 2) == 0','(1 / %s) == 1','not pr(%s)','[o + %s] == [o]','(o + %s) as uint64 == 8u64','(if %s == 0 { o } else { o }) == o','aligned(o + %s, 4)','(%s == 0) == true','s->ptr[%s] == 0','%s == 0 and k == 0','(%s as float32) == 0.0f32']
R=[('q','*q'),('q1','q[1]'),('pp','**pp'),('ppi','(*pp)[1]'),('fld','s2->n')]
B='owns o[0..2]; owns s->m; owns s->t;'
for j,w in enumerate(W):
    for rn,r in R:
        0 and a('7611','F_%02d%s'%(j,rn),FN+'resource R(o: int32*, q: int32*, pp: int32**, s: struct S*, s2: struct S*, k: int32) { %s fact %s; }\nverifying "p.c";\nint32 f() { ensures result == 0; }\n'%(B,w%r),C)
        own={'q':'owns *q;','q1':'owns q[0..2];','pp':'owns *pp; owns (*pp)[0..2];','ppi':'owns *pp; owns (*pp)[0..2];','fld':'owns s2->n;'}[rn]
        0 and a('7611','T_%02d%s'%(j,rn),FN+'resource R(o: int32*, q: int32*, pp: int32**, s: struct S*, s2: struct S*, k: int32) { %s fact %s; }\nverifying "p.c";\nint32 f() { ensures result == 0; }\n'%(B+own,w%r),C)
        for t in '': open('7611/%s_%02d%s/e'%(t,j,rn),'w').write(w%r)
