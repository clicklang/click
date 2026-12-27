E='step_until(function.exit); close();'
LB='step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n; INV } '
P={
'eq0':('z = m; free(m);','return z == 0;',''),
'eqself':('z = m; free(m);','int *y = z; return y == z;',''),
'copy':('z = m; free(m);','int *y = z; return y == q;',''),
'cast':('z = m; free(m);','unsigned long u = (unsigned long)z; return u == 5;',''),
'truth':('z = m; free(m);','if (z) { return 1; } return 0;',''),
'arg':('z = m; free(m);','use(z); return 0;',''),
'store':('z = m; free(m);','a[0] = z; return 0;',''),
'plus':('z = m; free(m);','int *y = z + 0; return y == q;',''),
'infree':('if (z != 0) { d = z == q; } z = m; free(m);','return d;','invariant d == 0 or d == 1;'),
'field':('a[0] = m; free(m);','return a[0] == q;',''),
'reset':('z = m; free(m); z = 0;','return z == q;',''),
'keep':('*m = 1; free(m); z = q;','return z == q;',''),
}
for n,(b,r,inv) in P.items():
    open(n+'.c','w').write('#include <stdlib.h>\nvoid use(int *p);\nint f(int **a, int *q) { int *z = 0; int d = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { %s } n = n + 1; } %s }\n'%(b,r))
    open(n+'.click','w').write(f'verifying "{n}.c";\nextern void use(int32* p) {{ ensures 0 == 0; }}\nint32 f(int32** a, int32* q) {{ owns a[0..1]; ensures result == 0 or result == 1; }} by {{ {LB.replace("INV",inv)}{E} }}\n')
