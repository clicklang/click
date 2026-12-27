H='''verifying "%s.c";
resource rb(h: struct h*) { owns *h; owns h->r[0..1]; }
resource rx(h: struct h*) { owns *h; owns h->r->x; }
resource one(o: struct record*) { owns *o; }
extern void copy1(struct record* d) { owns *d; }
extern void sw(struct h* h, struct record* r) { consumes *r; owns rb(h); ensures h->r == r; }
extern void swx(struct h* h, struct record* r) { consumes r->x; owns rx(h); ensures h->r == r; }
extern void rs(struct h* h, struct record* r) { requires h->r == r; owns rb(h); produces *r; }
extern void rsx(struct h* h, struct record* r) { requires h->r == r; owns rx(h); produces r->x; }
extern void setx(struct record* r) { owns r->x; }
extern void setc(struct record* r) { owns r->c; }
extern void tx(struct record* r) { consumes r->x; }
extern void bytes(uint8* p) { owns p[0..8]; }
extern void tbyte(uint8* p) { consumes p[1..2]; }
'''
EC='''struct record { char c; int x; };
struct h { struct record *r; int n; };
void copy1(struct record *d); void sw(struct h *h, struct record *r); void swx(struct h *h, struct record *r); void rs(struct h *h, struct record *r);
void rsx(struct h *h, struct record *r); void setx(struct record *r); void setc(struct record *r); void tx(struct record *r);
void bytes(unsigned char *p); void tbyte(unsigned char *p);
'''
def g(n,body,con,pr=''):
    open(n+'.c','w').write(EC+f'int f(struct h *h, struct record *o, int k) {{ int i = 0; while (i < 2) {{ i = i + 1; {body} }} return 0; }}\n')
    m=f'maintain by {{ {pr} }} ' if pr else ''
    open(n+'.click','w').write(H%n+f'int32 f(struct h* h, struct record* o, int32 k) {{ requires aligned(h, 8); requires 0 <= k and k < 3; requires aligned(o + k, 4); requires aligned(o + (k + 1), 4); requires aligned(o, 4); {con} ensures 0 == 0; }} by {{ step(); step(); loop {{ decreases 2 - i; invariant 0 <= i and i <= 2; {m}}} step_until(function.exit); close(); }}\n')
K='owns o[k..k+1]; '; O='owns o[0..4]; '; B='owns rb(h); '; X='owns rx(h); '
for t,c in(('k',K),('o',O),('kb',K+B),('ob',O+B),('kx',K+X),('ox',O+X)):
    g('ok_copy_'+t,'copy1(o + k);',c); g('ok_setx_'+t,'setx(o + k);',c); g('ok_both_'+t,'setx(o + k); setc(o + k);',c)
    g('ok_assign_'+t,'o[k].x = 1;',c); g('ok_fold_'+t,'i = i;',c,'step(); step(); fold(one(o + k)); unfold(one(o + k));')
    g('tx_'+t,'tx(o + k);',c); 
    if 'b' in t: g('sw_'+t,'sw(h, o + k);',c); g('ok_swrs_'+t,'sw(h, o + k); rs(h, o + k);',c); g('sw2_'+t,'sw(h, o + k); setx(o + k);',c)
    if 'x' in t: g('swx_'+t,'swx(h, o + k);',c); g('ok_swxrs_'+t,'swx(h, o + k); rsx(h, o + k);',c); g('swxc_'+t,'swx(h, o + k); setc(o + k);',c); g('swx_fold_'+t,'swx(h, o + k);',c.replace('owns rx(h);','owns rx(h); '))
    g('pad_'+t,'tbyte((unsigned char *)(o + k));',c); g('ok_bytes_'+t,'bytes((unsigned char *)(o + k));',c)
