CL=[('F1','result == 1'),('T5','result == 5')]
H='void w(int *a); void wn(int *a, int n); void w1(int *a); void wc(char *a); '
X='extern void w(int32* a) { owns a[0..100]; ensures a[50] == 5; } extern void w1(int32* a) { owns a[50..51]; ensures a[50] == 5; } extern void wn(int32* a, int32 n) { requires n >= 51 and n <= 100; owns a[0..n]; ensures a[50] == 5; } extern void wc(int8* a) { owns a[200..204]; } '
A='int f(void) { int a[100] = {0}; a[50] = 1; '
E=[('F1','result == 1'),('T5','result == 5')]; Z=[('F0','result == 0'),]
T('g1',H+A+'w(a); return a[50]; }',X+'int32 f() { ensures @; }',E)
T('g2',H+A+'w1(a); return a[50]; }',X+'int32 f() { ensures @; }',E)
T('g3',H+A+'w1(a); return a[49]; }',X+'int32 f() { ensures @; }',[('F1','result == 1'),('T0','result == 0')])
T('g4',H+A+'w1(a); return a[51]; }',X+'int32 f() { ensures @; }',[('F1','result == 1'),('T0','result == 0')])
T('g5',H+A+'wn(a, 60); return a[50]; }',X+'int32 f() { ensures @; }',E)
T('g6',H+A+'wn(a, 60); return a[59]; }',X+'int32 f() { ensures @; }',Z)
T('g7',H+A+'wn(a, 60); return a[60]; }',X+'int32 f() { ensures @; }',[('T0','result == 0'),('F1','result == 1')])
T('g8',H+A+'w1(a + 1); return a[51]; }',X+'int32 f() { ensures @; }',[('F0','result == 0'),('T5','result == 5')])
T('g9',H+A+'w1(a + 1); return a[50]; }',X+'int32 f() { ensures @; }',[('F5','result == 5'),('T1','result == 1')])

T('gb',H+'int f(int n) { int a[100] = {0}; wn(a, n); return a[n - 1]; }',X+'int32 f(int32 n) { requires n >= 51 and n <= 100; ensures @; }',Z)
T('gc',H+'int f(int k) { int a[200] = {0}; w1(a + k); return a[50]; }',X+'int32 f(int32 k) { requires k >= 0 and k <= 100; ensures @; }',Z)
T('gd',H+'int g[200]; int f(void) { g[50] = 1; w1(g); return g[50]; }',X+'int32 f() { owns g[0..200]; ensures @; }',E)
T('ge',H+'int f(int *p) { int a[100] = {0}; int *q = a; if (p == 0) { q = a + 1; } w1(q); return a[50]; }',X+'int32 f(int32* p) { ensures @; }',Z)
L=' by { step_until(loop(0).entry); loop { INV } step_until(function.exit); close(); }'
T('gf','int f(void) { int a[100] = {0}; int i = 0; while (i < 100) { a[i] = 1; i = i + 1; } return a[50]; }','int32 f() { ensures @; }'+L.replace('INV','owns a[0..100]; invariant 0 <= i and i <= 100; decreases 100 - i;'),Z)
T('gg','int f(void) { int a[100] = {0}; int i = 0; while (i < 1) { a[50] = 5; i = i + 1; } return a[50]; }','int32 f() { ensures @; }'+L.replace('INV','owns a[0..100]; invariant 0 <= i and i <= 1; decreases 1 - i;'),Z)
T('gh','int f(void) { int a[100] = {0}; int i = 0; while (i < 1) { a[50] = 5; i = i + 1; } return a[49]; }','int32 f() { ensures @; }'+L.replace('INV','owns a[50..51]; invariant 0 <= i and i <= 1; decreases 1 - i;'),[('F5','result == 5'),('T0','result == 0')])
T('gi','static void z(int *a, int n) { int i = 0; while (i < n) { a[i] = 0; i = i + 1; } } int f(void) { int a[100] = {0}; a[50] = 1; z(a, 100); return a[50]; }','int32 f() { ensures @; }',[('F1','result == 1')])
