E='step_until(function.exit); close();'
P={
'st_field':('int *m = malloc(4); if (m != 0) { a[0] = m; free(m); } return a[0] == q;',''),
'st_store':('int *z = 0; int *m = malloc(4); if (m != 0) { z = m; free(m); } a[0] = z; return 0;',''),
'lp_fieldcopy':('int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { a[0] = m; free(m); } n = n + 1; } int *y = a[0]; return y == 0;','L'),
'lp_param':('int n = 0; int *m = 0; while (n < 2) { m = malloc(4); if (m != 0) { free(m); } n = n + 1; } return m == q;','L'),
'lp_break':('int *z = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); break; } n = n + 1; } return z == q;','L'),
'lp_inner':('int *z = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { free(m); z = 0; } n = n + 1; } return z == q;','L'),
'lp_freeparam':('int *z = a[1]; int n = 0; while (n < 1) { free(z); n = n + 1; } return z == q;','P'),
'lp_fieldin':('int n = 0; int d = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { a[0] = m; free(m); } d = a[0] == q; n = n + 1; } return d;','D'),
}
for n,(b,k) in P.items():
    open(n+'.c','w').write('#include <stdlib.h>\nint f(int **a, int *q) { %s }\n'%b)
    inv='invariant d == 0 or d == 1;' if k=='D' else ''
    pr=f'by {{ step_until(loop(0).entry); loop {{ invariant 0 <= n and n <= 2; decreases 2 - n; {inv} }} {E} }}' if k else ''
    open(n+'.click','w').write(f'verifying "{n}.c";\nint32 f(int32** a, int32* q) {{ owns a[0..2]; ensures result == 0 or result == 1; }} {pr}\n')
