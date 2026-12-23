exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='w8'
IT='resource it(o: int32*, lo: int32, hi: int32) { forall (k: int32) where lo <= k and k < hi { owns o[k..k + 1]; } }\n'
C='int g(int *o, int lo, int hi) { return ((unsigned)hi - (unsigned)lo <= 1073741823u) ? 1 : 2; }\nint h(int *o, int n) { return g(o, -n, n); }\n'
G='int32 g(int32* o, int32 lo, int32 hi) { owns o[lo..hi]; requires lo < hi; ensures result == 1; }\n'
R='requires 0 < n; requires n <= 1000000000;'
def z(n,k,c,cl): cfd(O,k+'_'+n,c,cl)
z('fold','F',C,IT+G+'int32 h(int32* o, int32 n) { owns o[-n..0]; owns o[0..n]; %s ensures result == 1; } by { fold(it(o, -n, n)); unfold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R)
z('foldc','F',C.replace('int h(int *o, int n) { return g(o, -n, n); }','int h(int *o) { return g(o, -1000000000, 1000000000); }'),IT+G+'int32 h(int32* o) { owns o[-1000000000..0]; owns o[0..1000000000]; ensures result == 1; } by { fold(it(o, -1000000000, 1000000000)); unfold(it(o, -1000000000, 1000000000)); step_until(function.exit); close(); }\n')
z('own','F',C,IT+G+'int32 h(int32* o, int32 n) { owns it(o, -n, n); %s ensures result == 1; } by { unfold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R)
z('own_n','T',C,IT+G+'int32 h(int32* o, int32 n) { owns it(o, -n, n); %s ensures result == 1; } by { unfold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R.replace('1000000000','1000'))
C2=C+'int top(int *o) { return h(o, 1000000000); }\n'
K='int32 h(int32* o, int32 n) { owns it(o, -n, n); %s ensures result == 1; } by { unfold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R
z('top','F',C2,IT+G+K+'int32 top(int32* o) { owns o[-1000000000..0]; owns o[0..1000000000]; ensures result == 1; } by { fold(it(o, -1000000000, 1000000000)); step_until(function.exit); unfold(it(o, -1000000000, 1000000000)); close(); }\n')
z('top2','F',C2,IT+G+K+'int32 top(int32* o) { owns it(o, -1000000000, 1000000000); ensures result == 1; }\n')
# 7708
RD='resource r(p: uint8*, n: uint64, x: uint32) { owns p[0u64..n]; fact x + 1 <= n; fact p[x] == 5; }\n'
CC='int f(unsigned char *p) { p[4294967295u] = 5; p[4294967295u] = 7; return p[4294967295u]; }\n'
PF=' by { step(); have p[4294967295u32] == 5; fold(r(p, 8u64, 4294967295u32)); step(); unfold(r(p, 8u64, 4294967295u32)); step(); close(); }\n'
z('wr','F',CC,RD+'int32 f(uint8* p) { owns p[0u64..8u64]; owns p[4294967295u64..4294967296u64]; ensures result == 5; }'+PF)
z('wr2','F',CC,RD+'int32 f(uint8* p) { owns p[0u64..8u64]; owns p[4294967290u64..4294967300u64]; ensures result == 5; }'+PF)
z('wr3','F',CC,RD.replace('x + 1 <= n','x + 1u32 <= n')+'int32 f(uint8* p) { owns p[0u64..8u64]; owns p[4294967295u32..4294967296u64]; ensures result == 5; }'+PF)
z('wrt','T',CC.replace('return p[4294967295u]','return 7'),'int32 f(uint8* p) { owns p[4294967295u64..4294967296u64]; ensures result == 7; }\n')
