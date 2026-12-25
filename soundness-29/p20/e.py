import d
from d import C,L,I,T
import sys
C.clear()
G='int g[3];\n'
L('F_int','int r = g[2]; return 1;',top=G,res='views g[1..2];'); L('F_none','struct q r = *(struct q *)(void *)(g + 1); return 1;',top=G,res=''); L('F_half','struct q r = *(struct q *)(void *)(g + 1); return 1;',top=G,res='views g[1..2];')
L('F_halfb','struct q r = *(struct q *)(void *)(g + 1); return r.b;',top=G,res='views g[1..2];',en='result == result'); L('F_half0','struct q r = *(struct q *)(void *)(g + 1); return r.a;',top=G,res='views g[2..3];',en='result == result')
L('F_halfas','struct q r; r = *(struct q *)(void *)(g + 1); return 1;',top=G,res='views g[1..2];'); L('F_halfown','struct q r = *(struct q *)(void *)(g + 1); return 1;',top=G,res='owns g[1..2];'); L('F_halfsep','struct q r = *(struct q *)(void *)(g + 1); return 1;',top='int g; int h;\n',res='views g;')
Q='struct q G[3];\n'
L('F_q1','struct q r = G[1]; return 1;',top=Q,res='views G[0..1];'); L('F_q2','struct q r = *(G + 1); return 1;',top=Q,res='views G[0..1];'); L('F_qf','struct q r = *(G + 1); return 1;',top=Q,res='views G[1].a;'); L('F_qn','struct q r = *(G + 1); return 1;',top=Q,res=''); L('F_qf2','int r = G[1].b; return 1;',top=Q,res='views G[1].a;')
PS=dict(sig='int *p',ks='int32* p')
L('F_p','struct q r = *(struct q *)(void *)p; return 1;',res='views p[0..1];',**PS); L('F_pq','struct q r = *p; return 1;',sig='struct q *p',ks='struct q* p',res='views p->a;'); L('F_pq2','struct q r; r = *p; return r.b;',sig='struct q *p',ks='struct q* p',res='views p->a;',en='result == result'); L('F_w','*(struct q *)(void *)(g + 1) = s; return 1;',I,top=G,res='owns g[1..2];')
d.C[:]=C
# a caller that lent the other half, and one whose frame keeps it
L('F_frame','g[2] = 1; int x = take(); return g[2];',top=G+'int take(void) { struct q s; s.a = 1; s.b = 1; struct q r = *(struct q *)(void *)(g + 1); g[1] = r.b; return r.b; }\n',res='owns g[1..3];'); C[-1]=(C[-1][0],C[-1][1],'int32 take() { owns g[1..2]; ensures g[1] == result; }\n'+C[-1][2])
L('F_undef','int l[2]; l[0] = 1; return get((struct q *)(void *)l);',top='int get(struct q *p) { struct q r = *p; return r.a; }\n'); C[-1]=(C[-1][0],C[-1][1],'int32 get(struct q* p) { views p->a; ensures result == p->a; }\n'+C[-1][2])
L('F_undefg','struct q r = *(struct q *)(void *)(g + 1); return 1;',top=G,res='views g[1..2]; views uninitialized(g[2..3]);'); L('F_undefg2','struct q r = *(struct q *)(void *)(g + 1); return r.b;',top=G,res='consumes uninitialized(g[2..3]); views g[1..2];',en='result == result')
for c in C:
    r=[d.run(b,c) for b in ('m7c','l28')]; print(c[0],*[x[0] for x in r],r[-1][1][:200] if r[-1][0]!='ok' else '')
