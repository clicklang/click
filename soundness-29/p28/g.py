import subprocess
I='#include <stdlib.h>\n#include <stdio.h>\nint *id(int *x) { return x; }\nint *adv(int *x) { return x + 1; }\n'
T='int *q = malloc(12); if (q == 0) { return 2; } int *z = q + 1; int *t = u; if (u == z) { t = z; } *z = 1; if (u == z) { *t = 7; } else { *z = 7; } int x = *z; free(q); return x;'
for n,s,d,a in (('idp1','int *p','int *u = id(p); u = u + 1;','p'),('w','int *p','int *u = id(p) + 1;','p'),('idr','int *p, int *r','int *u = id(r);','p, p + 1'),('rq1','int *p, int *q0, int *u','','p, p, p + 1'),('advid','int *p','int *u = adv(id(p));','p')):
    open('x.c','w').write(I+'__attribute__((noipa)) int f(%s) { %s free(p); %s }\nint main(void) { int *p = malloc(12); p[0] = p[1] = 5; printf("%%d", f(%s)); }\n'%(s,d,T,a))
    print(n,*[cc+o+':'+subprocess.run(f'{cc} -w {o} x.c -o x && ./x',shell=True,capture_output=True,text=True).stdout for cc in ('gcc','clang') for o in ('-O0','-O1','-O2','-O3')])
