import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
C='''struct outer { int x; int m; int t[4]; };
struct outer gs; int s;
void mess(int *d); void messr(int *q, int a, int b); void fillr(int *q, int a, int b); int rd(const int *q, int n);
'''
K='''verifying "%s.c" as file;
extern void mess(int32* d) { consumes *d; produces uninitialized(*d); }
extern void messr(int32* q, int32 a, int32 b) { requires a <= b; consumes q[a..b]; produces uninitialized(q[a..b]); }
extern void fillr(int32* q, int32 a, int32 b) { requires a <= b; consumes uninitialized(q[a..b]); produces q[a..b]; }
extern int32 rd(const int32* q, int32 n) { requires 0 <= n; views q[0..n]; }
resource arr(p: int32*, n: int32) { owns p[0..n]; }
resource ha(n: int32) { let q: int32* where 0 == 0; owns arr(q, n); }
'''
E='step_until(function.exit); close(); '
def P(n,body,cl,by='',sig=('struct outer *n, int i, int j','struct outer* n, int32 i, int32 j')):
    open(n+'.c','w').write(C+f'int f({sig[0]}) {{ {body} }}\n'); open(n+'.click','w').write(K%n+f'int32 f({sig[1]}) {{ {cl} }} by {{ {by}{E}}}\n')
D='requires defined(n->t + i); '
for v,cut in (('T',4),('T3',3),('F',2)):
    own=f'consumes n->t[0..{cut}]; '+(f'consumes uninitialized(n->t[{cut}..4]); ' if cut<4 else '')
    P('df_lend_'+v,'return rd(n->t, i);',own+D)
own2='consumes n->t[0..2]; consumes uninitialized(n->t[2..4]); '
P('df_lend_T2','return rd(n->t, i);',own2+D+'requires i <= 2; ')
P('df_lend_G','return rd(n->t, i + 1);','consumes n->t[0..3]; consumes uninitialized(n->t[3..4]); '+D+'requires i <= 3; ')
P('df_mem_F','return rd(&n->m, i);','consumes n->m; consumes uninitialized(n->t[0..4]); requires defined(&n->m + i); requires i == 1; requires j == 1; ')
P('df_read_F','return n->t[i];','consumes n->t[0..2]; consumes uninitialized(n->t[2..4]); '+D+'requires i < 4; ')
P('df_read_T','return n->t[i];','consumes n->t[0..2]; consumes uninitialized(n->t[2..4]); '+D+'requires i < 2; ')
P('df_two_F','messr(n->t, i, 4); return rd(n->t, j);','consumes n->t[0..4]; '+D+'requires defined(n->t + j); ')
P('df_two_T','messr(n->t, i, 4); return rd(n->t, j);','consumes n->t[0..4]; '+D+'requires defined(n->t + j); requires j <= i; ')
P('df_two_G','messr(n->t, i, 4); return rd(n->t, j);','consumes n->t[0..4]; '+D+'requires defined(n->t + j); requires j <= i + 1; requires i < 4;')
P('df_two_H','messr(n->t, i, 4); fillr(n->t, i, j); return rd(n->t, 4);','consumes n->t[0..4]; '+D+'requires defined(n->t + j); requires i <= j; ')
P('df_two_T2','messr(n->t, i, 4); fillr(n->t, i, 4); return rd(n->t, 4);','consumes n->t[0..4]; '+D)
# globals: a member taken, another member read
P('gm_F','mess(&gs.m); return gs.m;','consumes file::gs.m; ')
P('gm_G','mess(&gs.m); return gs.x;','consumes file::gs.m; ')
P('gm_T','mess(&gs.m); return gs.x;','consumes file::gs.m; views file::gs.x; ')
P('gm_H','messr(gs.t, i, 4); return gs.t[j];','consumes file::gs.t[0..4]; requires defined(&file::gs.t[0] + i); requires 0 <= j and j <= i and i < 4; ')
P('gm_T2','messr(gs.t, i, 4); return gs.t[j];','consumes file::gs.t[0..4]; requires defined(&file::gs.t[0] + i); requires 0 <= j and j < i; ')
P('gm_I','n = &gs; mess(&n->m); return gs.m;','consumes file::gs.m; ')
P('gm_J','messr(&gs.m + i, 0, 1); return gs.m;','consumes file::gs.m; requires defined(&file::gs.m + i); requires i == 0; ')
# hidden range: a call takes an array whose place is hidden, then hands one back
kx='fold(arr(n->t, 4)); fold(ha(4)); let { q: z } = unfold(ha(4)); unfold(arr(z, 4)); '
P('hr_T','return 0;','consumes n->t[0..4]; ',kx)
P('hr_F','messr(n->t, i, 4); return rd(n->t, 4);','consumes n->t[0..4]; '+D,'step(); ')
