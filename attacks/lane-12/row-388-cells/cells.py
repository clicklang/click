# Programs whose loop pass leaves a freed pointer in a memory cell. truth: name good cell free use
import os
truth=open('truth','w')
B='struct box *b'
# name: C parameters, Click head, head clauses, local declarations, the cell, a second cell, extra owns
CELLS={
 'local':('','','','int *x = 0; int *y = 0;','x','y'),
 'param':('struct box *b','struct box* b','owns *b;','','b->p','b->q'),
 'struct':('','','','struct box s; s.p = 0; s.q = 0;','s.p','s.q'),
 'elem':('int **a','int32** a','owns a[0..2];','','a[0]','a[1]'),
 'var':('int **a, int k','int32** a, int32 k','owns a[0..2]; requires 0 <= k and k < 2;','','a[k]','a[1 - k]'),
 'array':('','','','int *t[2]; t[0] = 0; t[1] = 0;','t[0]','t[1]'),
 'global':('','','owns g; owns g2;','','g','g2'),
 'deref':('','','','int *x = 0; int *y = 0; int **h = &x; int **h2 = &y;','(*h)','(*h2)'),
 'nest':('struct out *o','struct out* o','owns *o;','','o->in.p','o->in.q'),
}
# name: body statements with C the cell, Q the second cell. fix = statements that make it safe at the end
FREES={
 'storefree':'int *m = make(); C = m; free(m);',
 'freecell':'int *m = make(); C = m; free(C);',
 'helper':'int *m = make(); C = m; drop(C);',
 'helperm':'int *m = make(); C = m; drop(m);',
 'cond':'int *m = make(); C = m; if (i == 2) { free(m); } else { C = 0; free(m); }',
 'condhelp':'int *m = make(); C = 0; if (i > 0) { C = m; } drop(m);',
 'copycell':'int *m = make(); Q = m; C = Q; Q = 0; free(m);',
 'call':'int *m = make(); C = m; tick(count); free(m);',
 'callafter':'int *m = make(); C = m; free(m); tick(count);',
 'swap':'int *m = make(); Q = m; free(m); C = Q; Q = 0;',
 'two':'int *m = make(); int *n = make(); C = m; Q = n; free(n); Q = 0; free(m);',
 'inner':'int *m = make(); C = m; int j = 0; while (j < 1) { free(m); j = j + 1; }',
 'innerall':'int j = 0; while (j < 2) { int *m = make(); C = m; free(m); j = j + 1; }',
 'swaptmp':'int *m = make(); Q = m; int *w = C; C = Q; Q = 0; free(m);',
}
USES={
 'next':('u = C == 0;','',''),
 'nextcopy':('int *d = C; u = d == 0;','',''),
 'nextarg':('u = isnull(C);','',''),
 'after':('','u = C == 0;',''),
 'copyafter':('','int *d = C; u = d == 0;',''),
 'argafter':('','u = isnull(C);',''),
 'cellcopy':('','Q = C; u = Q == 0;',''),
 'keepcmp':('','u = C == keep;',''),
 'second':('','int k2 = 0; while (k2 < 2) { u = C == 0; k2 = k2 + 1; }',''),
 'cond':('','','&& C == 0'),
}
FIX={'null':'C = 0;','keep':'C = keep;','other':None}
EXT='''extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
extern void drop(int32* p) { consumes p[0..1]; consumes allocation(p, 4); requires p != 0; }
extern int32 isnull(int32* p) { ensures result == 0 or result == 1; }
extern void tick(int32* count) { owns count[0..1]; }
'''
for cn,(cp,kp,hd,decl,C,Q) in CELLS.items():
    for fn,fr in FREES.items():
        for un,(top,aft,cond) in USES.items():
            for fx in (None,'null','keep','other'):
                sub=lambda s:s.replace('C',C).replace('Q',Q)
                if un=='cond' and fx!='null' and fx is not None: continue
                t,a,c=top,aft,cond
                if fx=='other':
                    if un=='cellcopy' : continue
                    if fn in('two','swaptmp'): continue
                    t,a,c=(z.replace('C','Q') for z in (t,a,c))
                end=FIX[fx] if fx in('null','keep') else ''
                n=f'{cn}_{fn}_{un}_{fx or "bad"}'
                os.makedirs(n,exist_ok=True)
                src='#include <stdlib.h>\nstruct box { int *p; int *q; };\nstruct out { int n; struct box in; };\nint *g; int *g2;\nint *make(void);\nvoid drop(int *p);\nint isnull(int *p);\nvoid tick(int *count);\n'
                src+=f'int f({cp+", " if cp else ""}int *keep, int *count) {{\n    {decl}\n    int u = 0;\n'
                if cp or cn=='global': src+=sub('    C = 0; Q = 0;\n')
                src+=f'    int i = 0;\n    while (i < 3 {sub(c)}) {{\n        {sub(t)}\n        {sub(fr)}\n        {sub(end)}\n        i = i + 1;\n    }}\n    {sub(a)}\n    return 0;\n}}\n'
                open(n+'/a.c','w').write(src)
                inner=''
                if fn in('inner','innerall'):
                    m='1' if fn=='inner' else '2'
                    ex='invariant j == 0 implies m[0..1] == m[0..1];' if False else ''
                    inner=f'''        maintain by {{
            step_until(loop(1).entry);
            loop {{
                invariant 0 <= i and i < 3;
                invariant 0 <= j and j <= {m};
                decreases {m} - j;
            }}
        }}
'''
                snd=''
                if un=='second':
                    l='2' if inner else '1'
                    snd=f'    step_until(loop({l}).entry);\n    loop {{ invariant 0 <= k2 and k2 <= 2; decreases 2 - k2; }}\n'
                k=f'verifying "a.c";\n{EXT}int32 f({kp+", " if kp else ""}int32* keep, int32* count) {{\n    {hd}\n    owns count[0..1];\n    ensures true;\n}} by {{\n    step_until(loop(0).entry);\n    loop {{\n        invariant 0 <= i and i <= 3;\n        decreases 3 - i;\n{inner}    }}\n{snd}    step_until(function.exit);\n    close();\n}}\n'
                open(n+'/a.click','w').write(k)
                truth.write(f'{n} {int(fx is not None)} {cn} {fn} {un}\n')
