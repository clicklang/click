exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_sp.py').read().split('# ---- 7666')[0])
O='7662b'
def E(n,loop,fact,ens='0 == 0',inv='0 <= i and i <= 3',dec='3 - i',x=''): cfd(O,n,'int g(int a) { return a; }\nint f(int n) { int i; int r; i = 0; r = 0; %s return i; }\n'%loop,'int32 g(int32 a) { ensures result == a; }\nint32 f(int32 n) { ensures %s; } by { step(); step(); step(); step(); loop ensuring { %s } { decreases %s; invariant %s; %s } step(); close(); }\n'%(ens,fact,dec,inv,x))
D='do { i = i + 1; } while (i < 3);'
for k,(l,fs) in {'do':(D,['0 <= i','1 <= i','i == 3','i >= 3','r == 0','i <= 3','i <= 4','n == n','0 == 0','not (i < 3)']),'dow':('do { r = 1; i = i + 1; } while (i < 3);',['r == 1','r <= 1','i == 3']),'inc':('while (i++ < 3) { r = 0; }',['r == 0','i == 4','1 <= i','i >= 4']),'sfx':('while (i < 3 && (r = i) < 2) { i = i + 1; }',['r == 2','i == 2','r == i']),'dobr':('do { i = i + 1; if (i == 2) { break; } } while (i < 3);',['i <= 3','0 <= i','1 <= i'])}.items():
    for j,ft in enumerate(fs):
        inv={'inc':'0 <= i and i <= 3 and r == 0','sfx':'0 <= i and i <= 2 and 0 <= r and r <= i','do':'0 <= i and i < 3 and r == 0','dow':'0 <= i and i < 3','dobr':'0 <= i and i < 3'}[k]
        E('T_%s%d'%(k,j),l,'fact %s;'%ft,inv=inv)
        cfd(O,'T_%s%d_noens'%(k,j),'int g(int a) { return a; }\nint f(int n) { int i; int r; i = 0; r = 0; %s return i; }\n'%l,'int32 f(int32 n) { ensures 0 == 0; } by { step(); step(); step(); step(); loop { decreases 3 - i; invariant %s; } have %s by { close(); } step(); close(); }\n'%(inv,ft))
