C='#include <stdlib.h>\nint f(void) { int *p = malloc(4); if (p == 0) { return 5; } free(p); int *q = malloc(4); if (q == 0) { return 5; } int r = (p == q); free(q); return r; }'
C2=C.replace('int r = (p == q);','int r = ((unsigned long)p == (unsigned long)q);')
C3='#include <stdlib.h>\nint f(void) { int *p = malloc(4); if (p == 0) { return 5; } unsigned long a = (unsigned long)p; free(p); int *q = malloc(4); if (q == 0) { return 5; } unsigned long b = (unsigned long)q; free(q); return a == b; }'
for n,c in (('pp',C),('pu',C2),('uu',C3)):
    T(n,c,'int32 f() { ensures @; }',[('F0','result == 0 or result == 5'),('T01','result == 0 or result == 1 or result == 5')])
