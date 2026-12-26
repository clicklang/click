C='struct s { int *d; int n; };\nvoid nop(void);\n'
K='resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }\nextern void nop() { ensures 0 == 0; }\n'
def w(n,c,k): open(n+'.c','w').write(C+c+'\n'); open(n+'.click','w').write(f'verifying "{n}.c";\n'+K+k+'\n')
P1='owns buf(p); requires aligned(p, 8); requires p->d == a; requires p->n == 1;'
T='step_until(function.exit); close(); }'
two='void f(struct s* p, struct s* q, int32* a, int32* b) { owns buf(p); owns buf(q); requires aligned(p, 8); requires aligned(q, 8); requires p->d == a; requires q->d == b; requires p->n == 1; requires q->n == 1; '
w('one','void f(struct s *p, struct s *q, int *a, int *b) { p->d = b; q->d = a; p->n = 0; nop(); }',two+'ensures separate(buf(q), memory(a[0])); } by { with (buf(p)) { with (buf(q)) { step(); step(); } } with (buf(p)) { step(); } '+T)
w('onehave','void f(struct s *p, struct s *q, int *a, int *b) { p->d = b; q->d = a; p->n = 0; nop(); }',two+'ensures 0 == 0; } by { with (buf(p)) { with (buf(q)) { step(); step(); } } with (buf(p)) { step(); } have separate(buf(q), memory(a[0])) by { close(); } '+T)
w('two','void f(struct s *p, int *a) { nop(); while (1) { nop(); break; } nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures separate(buf(p), memory(a[0])); }} by {{ with (buf(p)) {{ step(); }} loop {{ decreases 0; owns buf(p); maintain by {{ with (buf(p)) {{ step(); }} step(); }} }} '+T)
for n,cl in(('sep','separate(buf(p), memory(a[0]))'),('con','contains(buf(p), memory(a[0]))')):
    w('min_'+n,'void f(struct s *p, int *a) { nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures {cl}; }} by {{ with (buf(p)) {{ step(); }} '+T)
    w('minh_'+n,'void f(struct s *p, int *a) { nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures 0 == 0; }} by {{ with (buf(p)) {{ step(); }} have {cl} by {{ close(); }} '+T)
    w('no_'+n,'void f(struct s *p, int *a) { nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures {cl}; }} by {{ step(); '+T)
# the entry frame's leftovers: with an opening first, the body is "the caller's"
w('own2','void f(struct s *p, int *a) { nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures 0 == 0; produces *p; }} by {{ with (buf(p)) {{ step(); }} '+T)
w('unf_sep','void f(struct s *p, int *a) { nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures separate(buf(p), memory(a[0])); }} by {{ unfold(buf(p)); step(); fold(buf(p)); '+T)
w('late_sep','void f(struct s *p, int *a) { nop(); nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures separate(buf(p), memory(a[0])); }} by {{ step(); with (buf(p)) {{ step(); }} '+T)
w('fold_sep','void f(struct s *p, int *a) { nop(); }',f'void f(struct s* p, int32* a) {{ {P1} ensures separate(buf(p), memory(*p)); }} by {{ with (buf(p)) {{ step(); }} '+T)
