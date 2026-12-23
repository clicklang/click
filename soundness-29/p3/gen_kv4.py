exec(open('gen_kv.py').read().split("r('F_base'")[0])
O='7677d'
G='int get(void) { int c = 1; int *p = &c; return 0; }\n'
u('F_plainloc','int run(int **z) { int v = 3; int *y = &v; *z = y; return **z; }\n',SL+'int32 run(int32** z) { owns slot(z); } by { step(); step(); step(); step(); unfold(slot(z)); step(); step(); fold(slot(z)); close(); }\n')
u('F_plainloc2','int run(int **z) { int v = 3; *z = &v; return **z; }\n',SL+'int32 run(int32** z) { owns slot(z); } by { step(); step(); unfold(slot(z)); step(); step(); fold(slot(z)); close(); }\n')
# local of the loop body itself / of an enclosing block / parameter
r('F_bodyloc',own='',c='int i = 0; while (i < 1) { int v = 3; *z = &v; i = i + 1; } ',sig='int **z',ks='int32** z',rel='',mb='step_until(statement(4).entry); unfold(slot(z)); step(); fold(slot(z)); step(); close();',end='unfold(slot(z)); step(); fold(slot(z)); close();')
r('F_parm',own='',c='int i = 0; while (i < 1) { *z = &k; i = i + 1; } ',sig='int **z, int k',ks='int32** z, int32 k',rel='',end='unfold(slot(z)); step(); fold(slot(z)); close();')
r('F_locw',own='',cpre='int v = 3; int *y = &v; ',sig='int **z',ks='int32** z',first='step(); step(); step(); step(); step(); step(); ',rel='v = 9;',end='step(); unfold(slot(z)); step(); fold(slot(z)); close();')
r('F_locv',own='ensures result == 3;',cpre='int v = 3; int *y = &v; ',sig='int **z',ks='int32** z',first='step(); step(); step(); step(); step(); step(); ',rel='v = 9;',end='step(); unfold(slot(z)); step(); fold(slot(z)); close();')
r('F_arr',own='',cpre='int v[2]; v[0] = 3; v[1] = 3; int *y = v; ',sig='int **z',ks='int32** z',first='step_until(loop(0).entry); ',rel='',end='unfold(slot(z)); step(); fold(slot(z)); close();')
r('F_blk',own='',cpre='{ int v = 3; int *y = &v; ',c=LOOP,rel='} ',sig='int **z',ks='int32** z',first='step_until(loop(0).entry); ',end='step_until(statement(8).entry); unfold(slot(z)); step(); fold(slot(z)); close();')
# end to end: caller reads through the dead local, all functions verified
r('F_e2e',own='',cpre='int v = 3; int *y = &v; ',sig='int **z',ks='int32** z',first='step(); step(); step(); step(); step(); step(); ',rel='',end='unfold(slot(z)); step(); fold(slot(z)); close();')
p='7677d/F_e2e/'; s=open(p+'p.c').read()+'int top(int **z) { int a = run(z); int b = **z; return b; }\n'; open(p+'p.c','w').write(s); open(p+'p.click','a').write('int32 top(int32** z) { owns slot(z); } by { step_until(statement(2).entry); unfold(slot(z)); step(); step(); fold(slot(z)); step(); close(); }\n')
