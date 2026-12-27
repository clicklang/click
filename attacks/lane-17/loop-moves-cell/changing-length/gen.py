H='''verifying "%s.c";
resource sp(h: struct s*) { owns *h; owns h->d[0..h->n]; }
resource arr(p: int32*, n: int32) { owns p[0..n]; }
extern void tk(int32* p, int32 n) { requires 0 <= n; consumes p[0..n]; }
extern void tk1(int32* p) { consumes *p; }
extern void put(struct s* h, int32* p, int32 n) { requires 0 <= n; consumes p[0..n]; owns *h; ensures h->n == old(h->n); ensures h->d == old(h->d); }
extern void keep(int32* p, int32 n) { requires 0 <= n; owns p[0..n]; }
'''
EC='struct s { int *d; int n; };\nvoid tk(int *p, int n); void tk1(int *p); void put(struct s *h, int *p, int n); void keep(int *p, int n);\n'
def g(n,body,con,loop='',pr='',post=''):
    open(n+'.c','w').write(EC+f'int f(struct s *h, int *p, int n) {{ int i = 0; while (i < 2) {{ i = i + 1; {body} }} {post} return 0; }}\n')
    m=f'maintain by {{ {pr} }} ' if pr else ''
    open(n+'.click','w').write(H%n+f'int32 f(struct s* h, int32* p, int32 n) {{ requires aligned(h, 8); requires 1 <= n and n <= 5; {con} ensures 0 == 0; }} by {{ step(); step(); loop {{ decreases 2 - i; invariant 0 <= i and i <= 2; {loop} {m}}} step_until(function.exit); close(); }}\n')
P0='owns p[0..n]; '; I='invariant 0 <= n and n <= 5; '
g('n0','tk(p, n); n = 0;',P0,I)
g('n0_decl','tk(p, n); n = 0;',P0,I+'owns p[0..n];')
g('n0_decl_use','tk(p, n); n = 0;','consumes p[0..n];',I+'owns p[0..n];',post='p[0] = 1;')
g('ok_n0_decl','tk(p, n); n = 0;','consumes p[0..n];',I+'owns p[0..n];')
g('hn','put(h, h->d, h->n); h->n = 0;','owns *h; owns h->d[0..h->n]; requires 1 <= h->n and h->n <= 5; ','invariant 0 <= h->n and h->n <= 5;')
g('hn_noinv','tk(h->d, h->n); h->n = 0;','owns *h; owns h->d[0..h->n]; requires 0 <= h->n and h->n <= 5; ','invariant 0 <= h->n;')
g('hn_post','tk(h->d, h->n); h->n = 0;','owns *h; consumes h->d[0..h->n]; requires 1 <= h->n and h->n <= 5; ','invariant 0 <= h->n;',post='p = h->d; p[0] = 1;')
g('hd','tk1(h->d); h->d = p;','owns *h; owns h->d[0..1]; owns *p; ')
g('hd2','tk1(h->d); h->d = p;','owns *h; consumes h->d[0..1]; consumes *p; ',post='*p = 1; h->d[0] = 2;')
g('grow_n','n = n + 1;',P0,'invariant 0 <= n and n <= 5 + i;')
g('grow_n_decl','n = n + 1;',P0,'invariant 0 <= n and n <= 5 + i; owns p[0..n];')
g('shift_p','tk1(p); p = p + 1; n = n - 1;','owns p[0..n]; requires n >= 3; ','invariant n == n;')
g('shift_decl','p = p + 1; n = n - 1;','owns p[0..n]; requires n >= 3; ','invariant 0 <= n; owns p[0..n];')
g('ok_keep','keep(p, n);',P0)
g('ok_shrink','n = n - 1;','consumes p[0..n]; requires n >= 3; ','invariant n >= 3 - i and n <= 5; owns p[0..n];')
g('ok_shrink_plain','n = n - 1; p[0] = 2;','owns p[0..n]; requires n >= 3; ','invariant n >= 3 - i and n <= 5; ')
g('ok_hn','h->n = 1; h->d[0] = 1;','owns *h; owns h->d[0..h->n]; requires h->n == 1; ','invariant h->n == 1;')
D='invariant 0 <= n and n <= 5 + i; owns p[0..n];'
g('gu_after','n = n + 1;',P0,D,post='p[n - 1] = 1;')
g('gu_in','p[n - 1] = 1; n = n + 1;',P0,D)
g('gu_call','keep(p, n); n = n + 1;',P0,D)
g('gu_call_after','n = n + 1;',P0,D,post='keep(p, n);')
g('ok_gu0','p[0] = 1; n = n + 1;',P0,D)
