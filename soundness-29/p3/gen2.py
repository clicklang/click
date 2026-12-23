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
PAR='pp: int32**, p: int32*, q: int32*, s: struct_, z: Bool, k: int32, bs: List<Bool>, xs: List<int32>, ps: List<int32*>'.replace('s: struct_, ','')
ARG='pp, p, q, z, k, bs, xs, ps'
E={'int32':['pp[i] == 0','pp[i] == q','pp[i] != 0','pp[i][0] == 1','pp[k][i] == 1','*(p + i) == 1','p + i == q','&p[i] == q','&pp[i][1] == q','(pp[i] as uint64) == 8u64','(p + i) as uint64 == 8u64','((p + i) as uint64) != 8u64','(pp[i] as uint64) < 8u64','((pp[i] as uint64) as uint32) == 8u32','(if i == 0 { p } else { q }) == q','(if i == 0 { p } else { q })[0] == 3','(if z { pp[i] } else { q }) == q','(if pp[i] == 0 { 1 } else { 2 }) == k','(if pp[i] == q { p } else { q }) == q','[p + i] == [q]','[pp[i]] == ps','ps ++ [pp[i]] == [q]','[i] == xs','[[i]] == [xs]','[i == 0] == bs','[to_integer(i)] == [3]','[id32(i)] ++ xs == [k]','len([pp[i]]) == 1 and [pp[i]] == [q]','[pp[i]][0] == q','id32(i) == k','[(i as uint8)] == [3u8]','[(i as int64)] == [3i64]','[(i as uint16)] == [3u16]','big(i) == 3','pick(p, i)','(let w = pp[i]; w) == q','(let w = i; pp[w]) == q','(match Tag::Zero { Tag::Zero => pp[i], Tag::One => q }) == q','not (pp[i] == q)','pp[i] == q or z','(pp[i] == q) == z','exists (j: int32) { pp[i] == q and j == i }','forall (j: int32) { pp[i] == q }','exists (j: int32) { pp[i + j] == q and j == 0 }','(p[i] as int64) == 3i64','p[p[i]] == 3','pp[p[i]] == q','pp[i] == pp[k]','pp[i] < q','Tree::Node(i, Tree::Leaf) == Tree::Node(k, Tree::Leaf)','[Tree::Node(i, Tree::Leaf)] == [Tree::Node(k, Tree::Leaf)]','(i as float32) == 1.0f32','(p[i] & 3) == 1','pp[i] - q == 1','(pp[i] as uint8*) == (q as uint8*)','((pp[i] as uint8*) + 1) == (q as uint8*)','((pp + i) as int64) == 8i64','aligned(p + i, 4)','aligned(pp[i], 4)','xs[0..i] == [k]','at_(i)' ],
'uint64':['[i] == [3u64]','(pp[i]) == q','(i as uint32) == 3u32','[(i as uint32)] == [3u32]','(p + i) == q'],
'uint32':['[i] == [3u32]','pp[i] == q','[i == 3u32] == bs'],'uint8':['[i] == [3u8]','(i as int32) == k','pp[(i as int32)] == q'],
'Bool':['[i] == bs','i == z','(if i { p } else { q }) == q','[if i { p } else { q }] == ps'],
'Integer':['[i] == [3]','i == 3','[to_integer(k) + i] == [3]'],
'int32*':['[r] == [p]','r[0] == 1','*r == *p','(r as uint64) == 8u64','(if z { r } else { p }) == q','[r[0]] == xs','ps ++ [r] == [q]','[[r]] == [[p]]','[r == p] == bs','aligned(r, 4)','r + 1 == q','&r[1] == q','r == 0','[(r as uint64)] == [8u64]','pick(r, 0)','ps == [r]'],
'int32**':['r[1] == q','r[0][0] == 1','[r[0]] == ps','(r[0] as uint64) == 8u64','(if z { r[0] } else { p }) == q'],
'Tag':['[flag(t)] == [z]','pp[ix(t)] == q','p[ix(t)] == 3','(pp[ix(t)] as uint64) == 8u64','[t] == [Tag::Zero]','t == Tag::Zero','[ix(t)] == xs','(if flag(t) { p } else { q }) == q','[pp[ix(t)]] == ps','(match t { Tag::Zero => p, Tag::One => q }) == q','[match t { Tag::Zero => p, Tag::One => q }] == ps','(match t { Tag::Zero => 1, Tag::One => 2 }) == k','flag(t) == z','p + ix(t) == q','[[ix(t)]] == [xs]','[p + ix(t)] == ps'],
'List<int32>':['s == xs','[s] == [xs]','s ++ xs == [k]','len(s) == 1','pp[s[0]] == q','[pp[s[0]]] == ps']}
V={'int32*':'r','int32**':'r','Tag':'t','List<int32>':'s'}
i=0
for ty,l in E.items():
    v=V.get(ty,'i')
    for e in l:
        i+=1; n='%s%02d'%(ty.replace('*','P').replace('<','').replace('>',''),i)
        ex='exists (%s: %s) { %s }'%(v,ty,e); fa='forall (%s: %s) { %s }'%(v,ty,e)
        0 and a('7610','F_'+n,PRE+'theorem x(%s) {\n requires %s;\n ensures %s by { let w0 = obtain(%s); intro() { close(); } }\n}\n'%(PAR,ex,fa,ex))
        0 and a('7610','T_'+n,PRE+'theorem x(%s, w1: %s) {\n requires %s;\n ensures %s by { instantiate(%s, w1); witness(w1); close(); }\n}\n'%(PAR,ty,fa,ex,fa))
        pass
C='struct S { int m[2][4]; int t[4]; int n; int *ptr; }; struct N { int v; struct N *nx; };\nint f(void) { return 0; }\n'
FN='function g32(x: int32) -> int32 { x }\nfunction pr(x: int32) -> Bool { x == 0 }\nfunction rd(p: int32*) -> int32 { *p }\nspec enum O { N, S(int32) }\nfunction un(o: O) -> int32 { match o { O::N => 0, O::S(v) => v } }\n'
W=['%s == 0','not (%s == 0)','%s + 1 == 1','-%s == 0','%s < 3','(%s as int64) == 0i64','(%s as uint8) == 0u8','to_integer(%s) == 0','g32(%s) == 0','pr(%s)','[%s] == [0]','len([%s]) == 1','[1] ++ [%s] == [1, 0]','(if %s == 0 { 1 } else { 2 }) == 1','(if k == 0 { %s } else { 2 }) == 1','(let w = %s; w) == 0','(let w = %s; 0) == 0','exists (j: int32) { %s == j }','forall (j: int32) { %s <= 3 }','forall (j: int32) { 0 <= j and j < 2 implies o[j] == %s }','k == 0 implies %s == 0','k == 0 or %s == 0','o[%s] == 0','&o[%s] == o','o + %s == o','&s->m[%s][1] == o','s->m[%s][1] == 0','s->m[1][%s] == 0','s->t[%s] == 0','&s->t[%s] == o','un(O::S(%s)) == 0','O::S(%s) == O::S(0)','(match O::S(%s) { O::N => 0, O::S(v) => v }) == 0','(match O::S(0) { O::N => %s, O::S(v) => v }) == 0','(%s & 1) == 0','(%s << 1) == 0','(%s / 2) == 0','(1 / %s) == 1','not pr(%s)','[o + %s] == [o]','(o + %s) as uint64 == 8u64','(if %s == 0 { o } else { o }) == o','aligned(o + %s, 4)','(%s == 0) == true','s->ptr[%s] == 0','%s == 0 and k == 0','(%s as float32) == 0.0f32']
R=[('q','*q'),('q1','q[1]'),('pp','**pp'),('ppi','(*pp)[1]'),('fld','s2->n')]
B='owns o[0..2]; owns s->m; owns s->t;'
for j,w in enumerate(W):
    for rn,r in R:
        a('7611','F_%02d%s'%(j,rn),FN+'resource R(o: int32*, q: int32*, pp: int32**, s: struct S*, s2: struct S*, k: int32) { %s fact %s; }\nverifying "p.c";\nint32 f() { ensures result == 0; }\n'%(B,w%r),C)
        own={'q':'owns *q;','q1':'owns q[0..2];','pp':'owns *pp; owns (*pp)[0..2];','ppi':'owns *pp; owns (*pp)[0..2];','fld':'owns s2->n;'}[rn]
        a('7611','T_%02d%s'%(j,rn),FN+'resource R(o: int32*, q: int32*, pp: int32**, s: struct S*, s2: struct S*, k: int32) { %s fact %s; }\nverifying "p.c";\nint32 f() { ensures result == 0; }\n'%(B+own,w%r),C)
        for t in 'FT': open('7611/%s_%02d%s/e'%(t,j,rn),'w').write(w%r)
