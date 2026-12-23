exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
import subprocess,itertools
# inner constructs containing %s = body with transfer; (name, text, setup steps, transfer kinds)
I={'wh':'while (1) { %s }','dow':'do { %s } while (1);','for':'for (;;) { %s }','sw1':'switch (1) { case 1: %s }','swd':'switch (p + 0) { case 9: return 1; default: %s }',
 'whsw':'while (1) { switch (1) { case 1: %s } return 1; }','sww':'switch (1) { case 1: while (1) { %s } break; }','blk':'while (1) { { int z = 1; %s } }','dz':'do { %s } while (0);','ww':'while (1) { while (1) { %s } return 1; }','lab':'while (1) { int z = 0; z = z + 1; %s }'}
A={'p':'if (p != 0) %s; return 1;','b':'if (p != 0) { %s; } return 1;','s':'if (p != 0) { r = 1; %s; } return 1;','e':'if (p == 0) return 1; else %s;','eb':'if (p == 0) { return 1; } else { r = 1; %s; }','n':'if (p != 0) { if (p != 7) %s; return 1; } return 1;','ae':'if (p != 0) %s; else return 1;','ns':'if (p != 0) { { r = 1; %s; } } return 1;'}
ST={'step':'step();','step2':'step(); step();','stepc':'step(); close();','su':'step_until(function.exit);','suc':'step_until(function.exit); close();','ss':'step(); step_until(function.exit); close();','be':'step_until(loop(0).back_edge); close();','cl':'close();','em':''}
n=0
for (i,it),(a,at),t in itertools.product(I.items(),A.items(),('break','continue')):
    if t=='continue' and i not in ('dz',): continue
    body=it%(at%t); src='int f(int p) { int r = 0; while (1) { %s return 1; } return 0; }\n'%body
    for (s,st) in ST.items():
        if a not in ('p','s','e') and s not in ('step','ss','step2'): continue
        false_arm='finish(); step_until(function.exit); close();'
        o=(false_arm,st) if a in('e','eb') else (st,false_arm)
        if a=='n': o=('branch { true => { %s } false => { step_until(function.exit); close(); } }'%st,false_arm)
        pre='step(); '*{'blk':3,'lab':4,'for':2,'whsw':2,'ww':2,'sww':2,'sw1':1}.get(i,1)
        for pn,pr in (('',pre),('u','step_until(statement(2).entry); ')):
            if pn: continue
            cfd('7727b','F_%s_%s_%s_%s'%(i,a,t[0],s),src,'''int32 f(int32 p) { requires p >= 0 and p <= 2; ensures p != 0 implies result == 0; } by {
  step(); step();
  loop { decreases 1; maintain by { %s branch { true => { %s } false => { %s } } } }
  step_until(function.exit); close(); }
'''%(pr,o[0],o[1])); n+=1
    cfd('7727b','T_%s_%s_%s'%(i,a,t[0]),src,'int32 f(int32 p) { requires p >= 0 and p <= 2; ensures result == 1; } by { step(); step(); loop { decreases 1; maintain by { %s } } step_until(function.exit); close(); }\n'%(pre+'branch { true => { %s } false => { finish(); step_until(function.exit); close(); } }'%('finish(); branch { true => { finish(); step_until(function.exit); close(); } false => { finish(); step_until(function.exit); close(); } }' if a=='n' else 'finish(); step_until(function.exit); close();')))
print(n)
