P='#include <stdlib.h>\nint f(int *m, int c) { int i = 0; int *p = malloc(4); if (p == 0) { return 5; } int *q = p; '
def K(iv,n=1,dec=None): return 'int32 f(int32* m, int32 c) { requires c == 1; ensures @; } by { step(); step(); step(); step(); branch { true => { step(); close(); } false => { } } step_until(loop(0).entry); loop { owns p[0..1]; owns allocation(p, 4); '+iv+f' invariant 0 <= i and i <= {n}; decreases {n} - i; }} step_until(function.exit); close(); }}'
CL=[('F0','result == 0 or result == 5'),('T01','result == 0 or result == 1 or result == 5')]
I='invariant q == p; invariant i == 0;'
for v in ('p','q'):
  for j,(l,iv) in enumerate([('while (1) { i = i + 1; free(p); break; }',I),('while (1) { i = i + 1; if (c) { free(p); break; } free(p); break; }',I),('while (1) { i = i + 1; free(p); goto out; } out:',I),('while (1) { i = i + 1; if (i == 1) { free(q); break; } }',I),('while (i < 1) { i = i + 1; if (c) { free(p); break; } } ',I),('while (i < 2) { i = i + 1; if (i == 2) { free(p); break; } }','invariant q == p; invariant i <= 1;')]):
    T(f'{v}{j}',P+l+f' return {v} == m; }}',K(iv,2 if j==5 else 1),CL)
    T(f'{v}{j}ok',P+l+f' return i; }}',K(iv,2 if j==5 else 1),[('T','result == 1 or result == 2 or result == 5')])
