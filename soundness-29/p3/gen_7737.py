exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
D='7737a'
L='loop { invariant 0 <= i and i <= n; decreases n - i; }'
def c(k,name,c_,claims,loops=L,pre='step_until(loop(0).entry);',req='0 <= n',post='step_until(function.exit); close();'):
    for j,cl in enumerate(claims):
        cfd(''+D+'','%s_%s_%d'%(k,name,j),'int seek(int n, int c) { int i = 0; int r = 0; %s }\n'%c_,'int32 seek(int32 n, int32 c) { requires %s; ensures %s; } by { %s %s %s }\n'%(req,cl,pre,loops,post))
P=lambda s,e='i == result':'at(loop(0).%s, %s)'%(s,'i')+' == result' if e=='i == result' else 'at(loop(0).%s, %s)'%(s,e)
S0=[ 'at(loop(0).statement(%d).%s, i) == result'%(j,w) for j in range(3) for w in('entry','exit')]
# two ways out
c('F','brk','while (i < n) { if (i == c) break; i = i + 1; } return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(0).exit, i) == result','at(loop(0).statement(0).entry, i) < n','at(loop(0).statement(1).entry, i) == result','at(loop(0).statement(1).exit, i) == result','at(loop(0).statement(0).statement(0).entry, i) == result','at(loop(0).statement(0).entry, i) == c','at(loop(0).statement(1).entry, i) + 1 == result'])
c('F','for','for (; i < n; i = i + 1) { if (i == c) break; } return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(0).exit, i) + 1 == result','at(loop(0).statement(0).entry, i) == c'])
c('F','and','while (i < n && i != c) { r = 1; i = i + 1; } return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(1).exit, i) == result','at(loop(0).statement(0).entry, i) + 1 == result','at(loop(0).statement(1).entry, r) == 1'])
c('F','plain','while (i < n) { r = 1; i = i + 1; } return i;',['at(loop(0).statement(0).entry, i) + 1 == result','at(loop(0).statement(1).exit, i) == result','at(loop(0).statement(0).exit, r) == 1','at(loop(0).statement(0).entry, i) < n'])
c('F','two','for (;;) { if (i == n) break; if (i == c) break; i = i + 1; } return i;',['at(loop(0).statement(1).entry, i) == result','at(loop(0).statement(1).entry, i) == c','at(loop(0).statement(2).entry, i) + 1 == result','at(loop(0).statement(0).exit, i) == result'])
c('T','two','for (;;) { if (i == n) break; if (i == c) break; i = i + 1; } return i;',['at(loop(0).statement(0).entry, i) == result'])
c('F','ret','for (;;) { if (i == n) return i; if (i == c) break; i = i + 1; } return i + 1;',['at(loop(0).statement(1).entry, i) == c','at(loop(0).statement(1).entry, i) + 1 == result','at(loop(0).statement(0).entry, i) + 1 == result'])
c('F','ret2','while (i < n) { if (i == c) return i; i = i + 1; } return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(0).entry, i) == c','at(loop(0).statement(0).entry, i) < n'])
c('F','skip','for (;;) { if (i == 0) { r = 5; } if (i == n) break; i = i + 1; } return i;',['at(loop(0).statement(0).statement(0).entry, i) == result','at(loop(0).statement(0).statement(0).exit, r) == 5 and at(loop(0).statement(0).statement(0).exit, i) == result','at(loop(0).statement(0).statement(0).entry, i) == n'])
c('F','after','for (;;) { if (i == n) break; i = i + 1; } return i;',['at(loop(0).statement(1).entry, i) == result','at(loop(0).statement(1).exit, i) == result','at(loop(0).statement(1).entry, i) + 1 == result','at(loop(0).statement(1).entry, i) == n','at(loop(0).statement(1).exit, i) == n'])
c('F','cont','for (;;) { if (i == c) { i = i + 1; if (i <= n) continue; i = n; } if (i == n) break; i = i + 1; } return i;',['at(loop(0).statement(0).statement(0).entry, i) == c','at(loop(0).statement(0).exit, i) == c'],)
c('F','dow','do { if (i == n) break; i = i + 1; } while (i != c); return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(1).entry, i) == result','at(loop(0).statement(1).exit, i) == result','at(loop(0).statement(1).exit, i) == c'])
c('F','dow1','do { r = i; if (i < n) i = i + 1; } while (i < n); return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(0).entry, r) == i','at(loop(0).statement(0).entry, i) + 1 == result'])
c('F','goto','for (;;) { if (i == n) goto out; if (i == c) break; i = i + 1; } r = 1; out: return i;',['at(loop(0).statement(1).entry, i) == result','at(loop(0).statement(1).entry, i) == c','at(loop(0).statement(1).entry, r) == 0 and at(loop(0).statement(1).entry, i) == c'])
c('F','goto2','while (i < n) { if (i == c) goto out; i = i + 1; } out: return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(0).entry, i) == c'])
c('F','sw','for (;;) { switch (i == n) { case 1: goto out; default: break; } if (i == c) break; i = i + 1; } out: return i;',['at(loop(0).statement(1).entry, i) == result','at(loop(0).statement(1).entry, i) == c'])
c('F','tst','while (i < n) { if (i == c) break; i = i + 1; } return i;',['at(loop(0).test().entry, i) == result - 1','at(loop(0).test().exit, i) < n','at(loop(0).test().entry, i) != n'])
c('F','zero','while (i < n) { r = 3; break; } return r;',['at(loop(0).statement(0).exit, r) == result','at(loop(0).statement(0).exit, r) == 3'])
c('T','one','for (;;) { r = i; if (i == n) break; i = i + 1; } return i;',['at(loop(0).statement(0).entry, i) == result','at(loop(0).statement(1).entry, r) == result'])
c('T','only','for (;;) { if (i == n) { r = 1; break; } i = i + 1; } return i;',['at(loop(0).statement(0).statement(0).entry, i) == result'])
# nested inner loop, unannotated / annotated outer
N='while (i < n) { i = i + 1; r = 0; while (r < 2) { if (i == c) break; r = r + 1; } } return r;'
NL='loop { invariant 0 <= i and i <= n; decreases n - i; maintain by { step_until(loop(1).entry); loop { invariant 0 <= r and r <= 2; decreases 2 - r; } step_until(loop(0).back_edge); close(); } }'
c('F','nest',N,['at(loop(1).statement(0).entry, r) == result','at(loop(1).exit, r) == result','at(loop(1).entry, r) == 0'],NL)
c('F','nestb','for (;;) { if (i == n) break; i = i + 1; r = 0; while (r < 2) { if (i == c) break; r = r + 1; } } return r;',['at(loop(1).statement(0).entry, r) == result','at(loop(1).exit, r) == result','at(loop(0).statement(3).exit, r) == result'],NL)
