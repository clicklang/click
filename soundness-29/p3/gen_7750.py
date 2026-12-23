exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
def t(n,th,ty,app,claim,k='F',pre='',req=''):
    cfd('7750',k+'_'+n,pre+'int f(%s *p, %s *q) { return 0; }\n'%(ty,ty),th+'\nverifying "p.c";\nint32 f(%s* p, %s* q) { %s ensures %s; } by { %s step_until(function.exit); close(); }\n'%(ty.replace('int','int32') if ty=='int' else ty,ty.replace('int','int32') if ty=='int' else ty,req,claim,app))
Z='struct e { };\n'
for ty,pr in (('struct e',Z),('int',''),('struct b','struct b { char a[24]; };\n'),('struct h','struct h { char a[8589934592]; };\n')):
  g={'struct e':'z','int':'i','struct b':'b','struct h':'h'}[ty]
  t('nc'+g,'theorem t<T>(p: T*) { ensures not contains(memory(p[0..0]), memory(p[0..1])) by { close(); } }',ty,'apply(t(p));','not contains(memory(p[0..0]), memory(p[0..1]))','F' if g=='z' else 'T',pr)
  t('ns'+g,'theorem t<T>(p: T*) { ensures not separate(memory(p[0..1]), memory(p[0..1])) by { close(); } }',ty,'apply(t(p));','not separate(memory(p[0..1]), memory(p[0..1]))','F' if g=='z' else 'T',pr)
  t('co'+g,'theorem t<T>(p: T*) { ensures contains(memory(p[0..4]), memory(p[1..2])) by { close(); } }',ty,'apply(t(p));','contains(memory(p[0..4]), memory(p[1..2]))','T',pr)
  t('cn'+g,'theorem t<T>(p: T*, n: int32) { requires 2 <= n; ensures contains(memory(p[0..n]), memory(p[1..2])) by { close(); } }',ty,'apply(t(p, 2147483647));','contains(memory(p[0..2147483647]), memory(p[1..2]))','F' if g=='h' else 'T',pr)
  t('sp'+g,'theorem t<T>(p: T*) { ensures separate(memory(p[0..1]), memory(p[1..2])) by { close(); } }',ty,'apply(t(p));','separate(memory(p[0..1]), memory(p[1..2]))','T',pr)
  t('spn'+g,'theorem t<T>(p: T*, n: int32) { requires 0 < n; ensures separate(memory(p[0..1]), memory(p[n..n])) by { close(); } }',ty,'apply(t(p, 2));','separate(memory(p[0..1]), memory(p[2..2]))','T',pr)
S8='theorem s<T>(p: T*) { ensures address(p + 1) == address(p) + 8u64 by { close(); } }\n'
# indirect routes to the step
t('dir',S8,'int','apply(s(p));','address(p + 1) == address(p) + 8u64')
t('wrap',S8+'theorem w<T>(p: T*, q: T*) { ensures p == p by { apply(s(p)); close(); } }','int','apply(w(p, q));','address(p + 1) == address(p) + 8u64')
t('fun','function nx<T>(p: T*) -> T* { p + 1 }\ntheorem w<T>(p: T*, q: T*) { requires q == nx(p); ensures address(q) == address(p) + 8u64 by { close(); } }','int','apply(w(p, p + 1));','address(p + 1) == address(p) + 8u64')
t('fun2','function nx<T>(p: T*, q: T*) -> Bool { address(p) + 8u64 == address(q) }\ntheorem w<T>(p: T*) { ensures nx(p, p + 1) by { reveal(nx(p, p + 1)); close(); } }','int','apply(w(p)); have address(p) + 8u64 == address(p + 1) by { reveal(nx(p, p + 1)); close(); }','address(p + 1) == address(p) + 8u64')
t('prop','theorem w<T>(p: T*, P: Prop) { requires address(p + 1) == address(p) + 8u64 implies P; ensures P by { close(); } }','int','apply(w(p, 0 == 1));','0 == 1')
t('pred','predicate bad(p: Integer) { p == 0 }\ntheorem w<T>(p: T*, a: uint64, b: uint64) { requires a == address(p + 1); requires b == address(p); ensures a == b + 8u64 by { close(); } }','int','apply(w(p, address(p + 1), address(p)));','address(p + 1) == address(p) + 8u64')
t('box','spec enum Box<A> { Full(A*), Empty }\ntheorem w<T>(b: Box<T>, q: T*) { requires b == Box::Full(q); ensures match b { Box::Full(p) => address(p + 1) == address(p) + 8u64, Box::Empty => 1 == 1 } by { close(); } }','int','apply(w(Box::Full(p), p));','address(p + 1) == address(p) + 8u64')
t('two','theorem w<T, U>(p: T*, q: U*) { ensures address(q + 1) == address(q) + 8u64 by { close(); } }','int','apply(w(&p, q));','address(q + 1) == address(q) + 8u64')
t('two2','theorem w<T, U>(p: T*, q: U*) { ensures address(p + 1) == address(p) + 8u64 by { close(); } }','int','apply(w(q, &p));','address(q + 1) == address(q) + 8u64')
t('pp','theorem w<T>(p: T**) { ensures address(*p + 1) == address(*p) + 8u64 by { close(); } }','int','apply(w(&p));','address(p + 1) == address(p) + 8u64')
t('val','theorem w<T>(x: T, p: T*) { requires p == p; ensures x == x by { close(); } }','int','apply(w(3, p));','0 == 1')
t('vw','theorem w<T>(p: T*, a: uint64) { requires viewable(p[0..2]); ensures address(p) <= 18446744073709551599u64 by { close(); } }','int','apply(w(p, 0));','0 == 1',req='views p[0..2];')
t('ex','theorem w<T>(p: T*) { ensures exists (q: T*) { address(q) == address(p) + 8u64 and separate(memory(p[0..1]), memory(q[0..1])) } by { witness(p + 1); close(); } }','int','apply(w(p));','0 == 1')
t('sz','theorem w<T>(p: T*) { ensures sizeof(T) == 8 by { close(); } }','int','apply(w(p));','sizeof(int32) == 8')
t('al','theorem w<T>(p: T*) { requires aligned(p, 8); ensures aligned(p + 1, 8) by { close(); } }','int','apply(w(p));','aligned(p + 1, 8)',req='requires aligned(p, 8);')
t('lay','theorem w<T>(p: T*) { ensures (p + 1 as (uint8*)) == (p as (uint8*)) + 8 by { close(); } }','int','apply(w(p));','address(p + 1) == address(p) + 8u64')
