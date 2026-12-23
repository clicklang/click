src=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_leak.py').read().replace("p3/7638/'","p3/7638c/'")
exec(src.split('# true: hand back')[0])
RC='int f(%s i) { int *p = calloc(4, 4); if (p == 0) return 0; int *q = realloc(p, 32); if (q == 0) { free(p); return 0; } int r = q[%s]; free(q); return r; }'
B='by { step(); step(); branch { true => { step_until(function.exit); close(); } false => {} } step(); branch { true => { step_until(function.exit); close(); } false => {} } %s step_until(function.exit); close(); }'
w('T_req',RC%('int','i % 4'),'int32 f(int32 i) { requires 0 <= i; requires 0 <= i % 4 and i % 4 < 4; ensures true; }')
w('T_hv',RC%('int','i % 4'),'int32 f(int32 i) { requires 0 <= i; ensures true; } '+B%'have 0 <= i % 4 and i % 4 < 4 by { close(); }')
w('T_hv0',RC%('int','i % 4'),'int32 f(int32 i) { requires 0 <= i; ensures true; } '+B%'have 0 <= i by { close(); }')
w('T_hvu',RC%('unsigned','i % 4'),'int32 f(uint32 i) { ensures true; } '+B%'have i % 4u32 < 4u32 by { close(); }')
w('T_hvd',RC%('int','i / 4'),'int32 f(int32 i) { requires 0 <= i and i < 16; ensures true; } '+B%'have 0 <= i / 4 and i / 4 < 4 by { close(); }')
w('T_ctl',RC%('int','i & 3'),'int32 f(int32 i) { ensures true; } '+B%'')
w('T_plainmod','int f(int i) { int *p = calloc(4, 4); if (p == 0) return 0; int r = p[i % 4]; free(p); return r; }','int32 f(int32 i) { requires 0 <= i; ensures true; }'); w('T_partinit','int f(int i) { int a[8]; a[0] = 1; a[1] = 1; a[2] = 1; a[3] = 1; return a[i % 4]; }','int32 f(int32 i) { requires 0 <= i; ensures result == 1; }')
