B='resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }\n'
H='struct s { int *d; int n; };\n'
I='import click::separation;\n'
def star(p,x):
    parts=f'memory(*{p}) * memory({p}->d[0..{p}->n])'
    return f'''    have contains({parts}, buf({p})) by {{ close(); }}
    have separate({parts}, memory({x})) by {{
        apply(separation::separate_star(memory(*{p}), memory({p}->d[0..{p}->n]), memory({x})));
        close();
    }}
    have contains(memory({x}), memory({x})) by {{ apply(separation::contains_refl(memory({x}))); close(); }}
    have separate(buf({p}), memory({x})) by {{
        apply(separation::separate_restrict({parts}, memory({x}), buf({p}), memory({x})));
        close();
    }}
'''
def w(n,c,sig,spec,pf,ext='',claim=None):
    open(n+'.c','w').write(H+c+'\n')
    open(n+'.click','w').write(f'{I}verifying "{n}.c";\n{B}{ext}void f({sig}) {{\n{spec}    ensures {claim};\n}} by {{\n{pf}    step_until(function.exit); close();\n}}\n')
# 1 swapped
SW='extern void swp(struct s* p, struct s* q) { owns *p; owns *q; ensures p->d == old(q->d); ensures q->d == old(p->d); ensures p->n == old(q->n); ensures q->n == old(p->n); }\n'
c='void swp(struct s *p, struct s *q);\nvoid f(struct s *p, struct s *q, int *x) { swp(p, q); }'
sp='    owns buf(p); owns buf(q); requires aligned(p, 8); requires aligned(q, 8);\n    requires p->n == 1; requires q->n == 1;\n    requires separate(buf(p), memory(*x)); requires separate(buf(q), memory(*x));\n'
op='    with (buf(p)) { with (buf(q)) { step(); } }\n'
for r in 0,1: w(f'swap{r}',c,'struct s* p, struct s* q, int32* x',sp,op+(star('q','*x') if r else ''),SW,'separate(buf(q), memory(*x))')
# 2 grew
c='void f(struct s *p, int *a, int *x) { p->n = 2; }'
sp='    owns buf(p); consumes a[1..2]; requires aligned(p, 8); requires p->d == a; requires p->n == 1;\n    requires separate(buf(p), memory(*x)); requires separate(memory(a[0..2]), memory(*x));\n'
op='    with (buf(p)) { step(); }\n'
for r in 0,1: w(f'grow{r}',c,'struct s* p, int32* a, int32* x',sp,op+(star('p','*x') if r else ''),'','separate(buf(p), memory(*x))')
# 3 moved
c='void f(struct s *p, int *b, int *x) { p->d = b; }'
sp='    owns buf(p); consumes b[0..1]; requires aligned(p, 8); requires p->n == 1;\n    requires separate(buf(p), memory(*x)); requires separate(memory(b[0..1]), memory(*x));\n'
for r in 0,1: w(f'move{r}',c,'struct s* p, int32* b, int32* x',sp,op+(star('p','*x') if r else ''),'','separate(buf(p), memory(*x))')
# 4 one arm
c='void nop(void);\nvoid f(struct s *p, int *x, int c0) { if (c0) { p->n = 1; } nop(); }'
sp='    owns buf(p); requires aligned(p, 8); requires p->n == 1;\n    requires separate(buf(p), memory(*x));\n'
N='extern void nop() { ensures 0 == 0; }\n'
s='have separate(buf(p), memory(*x)) by { close(); } '
w('arm0',c,'struct s* p, int32* x, int32 c0',sp,'    branch { true => { with (buf(p)) { step(); } } false => { } }\n',N,'separate(buf(p), memory(*x))')
w('arm1',c,'struct s* p, int32* x, int32 c0',sp,'    branch ensuring { fact separate(buf(p), memory(*x)); } {\n        true => { with (buf(p)) { step(); } '+s+'}\n        false => { '+s+'}\n    }\n',N,'separate(buf(p), memory(*x))')
# Without the last commit: opened and folded again, a `contains` claim
c='void f(struct s *p, int *x) { p->n = 1; }'
sp='    owns buf(p); requires aligned(p, 8); requires p->n == 1;\n    requires contains(buf(p), memory(*x));\n'
ch='    have contains(buf(p), memory(*x)) by { apply(separation::contains_trans(buf(p), at(function.entry, buf(p)), memory(*x))); close(); }\n'
for r in 0,1: w(f'refold{r}',c,'struct s* p, int32* x',sp,op+(ch if r else ''),'','contains(buf(p), memory(*x))')
