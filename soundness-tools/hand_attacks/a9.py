P='#include <stdlib.h>\nint f(int c) { int i = 0; int *p = malloc(4); if (p == 0) { return 5; } int *q = p; '
def K(iv,n=1,end='step_until(function.exit); close();'): return 'int32 f(int32 c) { requires c == 1; ensures @; } by { step(); step(); step(); step(); branch { true => { step(); close(); } false => { } } step_until(loop(0).entry); loop { owns p[0..1]; owns allocation(p, 4); '+iv+f' invariant 0 <= i and i <= {n}; decreases {n} - i; }} '+end+' }'
E=' int *n = malloc(4); if (n == 0) { return 5; } int r = (%s == n); free(n); return r; '
CL=[('F0','result == 0 or result == 5'),('T01','result == 0 or result == 1 or result == 5')]
Z=[('T0','result == 0 or result == 5')]
T('m1',P+'while (i < 1) { i = i + 1; if (i == 1) { free(p); q = p; goto out; } } free(p); out: return 0; }',K('invariant q == p;'),Z)
T('m2',P+'while (i < 1) { i = i + 1; free(p); q = p; return 0; } free(p); return 0; }',K('invariant q == p;'),Z)
T('m3',P+'while (i < 1) { i = i + 1; free(p); q = 0; if (p == q) { return 1; } return 0; } free(p); return 0; }',K('invariant q == p;'),Z)
T('m4',P+'while (i < 1) { i = i + 1; free(p);'+E%'p'+'} free(p); return 0; }',K('invariant q == p;'),CL)
T('m5',P+'while (i < 1) { i = i + 1; free(p);'+E%'q'+'} free(p); return 0; }',K('invariant q == p;'),CL)
T('m6',P+'while (i < 1) { i = i + 1; free(p); break; } '+E%'p'+'}',K('invariant q == p; invariant i == 0;'),CL)
T('m7',P+'while (1) { i = i + 1; free(p); break; } '+E%'p'+'}',K('invariant q == p; invariant i == 0;'),CL)
T('m8',P+'while (1) { i = i + 1; free(p); q = p; break; } return 0; }',K('invariant q == p; invariant i == 0;'),Z)
T('m9',P+'while (1) { i = i + 1; free(q); break; } '+E%'p'+'}',K('invariant q == p; invariant i == 0;'),CL)
