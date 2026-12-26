def w(n,c,pr,cl='separate(buf(p), memory(*x))'):
    open(n+'.c','w').write('struct s { int *d; int n; };\nvoid nop(void);\nvoid f(struct s *p, int *x, int c0) { '+c+' nop(); }\n')
    open(n+'.click','w').write(f'verifying "{n}.c";\nresource buf(p: struct s*) {{ owns *p; owns p->d[0..p->n]; }}\nextern void nop() {{ ensures 0 == 0; }}\nvoid f(struct s* p, int32* x, int32 c0) {{ owns buf(p); requires aligned(p, 8); requires p->n == 1; requires separate(buf(p), memory(*x)); ensures 0 == 0; }} by {{ {pr} step_until(function.exit); close(); }}\n')
C='if (c0) { p->n = 1; }'; W='with (buf(p)) { step(); }'; H='have separate(buf(p), memory(*x)) by close();'
w('arm_one',C,'branch { true => { '+W+' } false => { } } '+H)
w('arm_both','if (c0) { p->n = 1; } else { p->n = 1; }','branch { true => { '+W+' } false => { '+W+' } } '+H)
w('arm_have',C,'branch { true => { '+W+' '+H+' } false => { '+H+' } } '+H)
w('arm_ensuring',C,'branch ensuring { fact separate(buf(p), memory(*x)); } { true => { '+W+' '+H+' } false => { '+H+' } } '+H)
w('arm_entry',C,'branch { true => { '+W+' } false => { } } have separate(at(function.entry, buf(p)), memory(*x)) by close();')
w('BAD_grow','if (c0) { p->n = 0; }','branch { true => { '+W+' } false => { } } have separate(buf(p), memory(p->d[0..1])) by close();')
