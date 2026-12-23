exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_w8.py').read().split("z('fold'")[0].replace("O='w8'","O='w9'"))
K='int32 h(int32* o, int32 n) { owns it(o, -n, n); %s ensures result == 1; } by { unfold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R
C2=C+'int top(int *o, int n) { return h(o, n); }\n'
z('two','F',C2,IT+G+K+'int32 top(int32* o, int32 n) { owns it(o, -n, 0); owns it(o, 0, n); %s ensures result == 1; } by { fold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R)
z('two2','F',C2,IT+G+K+'int32 top(int32* o, int32 n) { consumes it(o, -n, 0); consumes it(o, 0, n); %s ensures result == 1; } by { unfold(it(o, -n, 0)); unfold(it(o, 0, n)); fold(it(o, -n, n)[..]); fold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R)
z('two3','F',C2,IT+G+K+'int32 top(int32* o, int32 n) { consumes o[-n..0]; consumes o[0..n]; %s ensures result == 1; } by { fold(it(o, -n, n)[..]); fold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R)
z('clause','F',C2,IT+G+K+'int32 top(int32* o, int32 n) { consumes o[-n..0]; consumes o[0..n]; %s ensures result == 1; }\n'%R)
IT64='resource it(o: int32*, lo: int64, hi: int64) { forall (k: int64) where lo <= k and k < hi { owns o[k..k + 1]; } }\n'
z('i64','F',C2,IT64+G+'int32 h(int32* o, int32 n) { owns it(o, -(n as int64), n as int64); %s ensures result == 1; } by { unfold(it(o, -(n as int64), n as int64)); step_until(function.exit); close(); }\nint32 top(int32* o, int32 n) { consumes o[-n..0]; consumes o[0..n]; %s ensures result == 1; } by { fold(it(o, -(n as int64), n as int64)); step_until(function.exit); close(); }\n'%(R,R))
z('views','F',C,IT.replace('owns','views')+G.replace('owns','views')+'int32 h(int32* o, int32 n) { owns o[-n..0]; owns o[0..n]; %s ensures result == 1; } by { fold(it(o, -n, n)); unfold(it(o, -n, n)); step_until(function.exit); close(); }\n'%R)
z('viewsin','F',C,IT+G.replace('owns','views')+'int32 h(int32* o, int32 n) { views it(o, -n, n); %s ensures result == 1; } by { observe(it(o, -n, n)); step_until(function.exit); close(); }\n'%R)
z('sh','F',C.replace('int *o','short *o').replace('1073741823u','2147483647u'),IT.replace('int32*','int16*')+G.replace('int32*','int16*')+'int32 h(int16* o, int32 n) { owns it(o, -n, n); requires 0 < n; requires n <= 2000000000; ensures result == 1; } by { unfold(it(o, -n, n)); step_until(function.exit); close(); }\n')
