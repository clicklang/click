import subprocess,os,sys
S=os.environ['S']
Q='    int *q = malloc(4);\n    if (q == 0) return 7;\n    int *t = R;\n    if (R == q) t = q;\n    *q = 1;\n    if (R == q) *t = 7; else *q = 7;\n    int x = *q;\n    free(q);\n    return x;\n}\n'
A='    consumes p[0..1];\n    consumes allocation(p, 4);\n    ensures result == 7;\n}'
P=[('symbolic_index','A pointer read at a symbolic index','int f(int **a, int i, int *p) {\n    free(p);\n'+Q.replace('R','a[i]'),
 'int32 f(int32** a, int32 i, int32* p) {\n    views a[0..3];\n    requires 0 <= i and i < 3;\n    requires a[i] == p;\n'+A,'int *a[3]; a[1] = malloc(4); a[1][0] = 5; printf("%d", f(a, 1, a[1]));'),
('global','A pointer read from a global','int *g;\nint f(int *p) {\n    free(p);\n'+Q.replace('R','g'),'int32 f(int32* p) {\n    views g;\n    requires g == p;\n'+A,'g = malloc(4); *g = 5; printf("%d", f(g));'),
('owned_after_loop','An owned pointer read after a loop that does not state its value','struct box { int *p; };\nint f(struct box *b, int *p, int *g) {\n    free(p);\n    int i = 0;\n    while (i < 2) { g[i] = i; i = i + 1; }\n'+Q.replace('R','b->p'),
 'int32 f(struct box* b, int32* p, int32* g) {\n    owns b->p;\n    owns g[0..2];\n    requires b->p == p;\n'+A+' by {\n    step_until(loop(0).entry);\n    loop {\n        invariant 0 <= i and i <= 2;\n        decreases 2 - i;\n    }\n}','int g[2]; struct box b; b.p = malloc(4); *b.p = 5; printf("%d", f(&b, b.p, g));')]
for n,t,c,k,m in P:
    fn='%s.md'%n; open(fn,'w').write(f'# {t}\n\nClick should refuse this. It proves 7, and gcc prints 1 at `-O2`.\n\n```c filename=t.c\n#include <stdlib.h>\n{c}```\n\n```click\nverifying "t.c";\n{k}\n```\n\n```expect\nfail: use of a pointer into a freed allocation\n```\n')
    open('x.c','w').write('#include <stdio.h>\n#include <stdlib.h>\n'+c.replace('\nint f(','\n__attribute__((noipa)) int f(') +'int main(void) { %s }\n'%m)
    o=[cc+op+':'+subprocess.run(f'{cc} -w {op} x.c -o x && ./x',shell=True,capture_output=True,text=True).stdout for cc in('gcc','clang') for op in('-O0','-O1','-O2','-O3')]
    v=[]
    for b in('rel363','370v','363b'):
        p=subprocess.run([S+'/bin/click-'+b,'verify',fn],capture_output=True,text=True); v.append('ACC' if p.returncode==0 else 'REF '+' '.join((p.stdout+p.stderr).split())[:140])
    print(n,*o,*v)
