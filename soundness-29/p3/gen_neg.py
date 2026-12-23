import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7625n'
os.makedirs(B, exist_ok=True); os.chdir(B)
V='(if (exists(j: int32) { j == x }) { 1 } else { 2 })'
VI='(if (x == 0 implies x == 0) { 1 } else { 2 })'
def th(n,req,ens,by='close();',sig='x: int32'):
    os.makedirs(n, exist_ok=True); open(n+'/p.click','w').write('theorem t(%s) { %s ensures %s by { %s } }\n'%(sig,'requires %s;'%req if req else '',ens,by)); open(n+'/e','w').write(req+' => '+ens)
def cf(n,req,ens,body='return 0;',by=''):
    os.makedirs(n, exist_ok=True); open(n+'/p.c','w').write('int f(int x) { %s }\n'%body); open(n+'/p.click','w').write('verifying "p.c";\nint32 f(int32 x) { %s ensures %s; } %s\n'%('requires %s;'%req if req else '',ens,by)); open(n+'/e','w').write(req+' => '+ens)
for vn,v in (('q',V),('i',VI)):
    E1='exists(k: int32) { %s == 1 }'%v; E2='exists(k: int32) { %s == 2 }'%v
    # E1 is true for every x, E2 is false for every x
    cf('F_%s_req'%vn,E1,'0 == 1'); cf('F_%s_reqor'%vn,'x == 3 or (%s)'%E1,'x == 3','return 0;'); cf('F_%s_ensnot'%vn,'','not (%s)'%E1); cf('F_%s_ensimp'%vn,'','(%s) implies 0 == 1'%E1); cf('F_%s_reqimp'%vn,'(%s) implies x == 3'%E2,'x == 3')
    cf('F_%s_reqnot'%vn,'not (%s)'%E2,'x == 3'); cf('F_%s_iff'%vn,'(%s) implies x == 3'%E1,'x == 4'); th('F_%s_impl2'%vn,'((%s) implies x == 3) implies x == 4'%E1,'x == 4')
    for m,(inv,ens) in {'inv':(E1,'result == 9'),'invnot':('not (%s)'%E1,'result == 9'),'invimp':('(%s) implies i == 9'%E1,'result == 9'),'invor':('i == 9 or (%s)'%E1,'result == 9')}.items():
        cf('F_%s_%s'%(vn,m),'',ens,'int i = 0; while (i < 3) { i = i + 1; } return i;','by { step(); step(); loop { invariant 0 <= i and i <= 3; invariant %s; decreases 3 - i; } step(); close(); }'%inv)
    # only some paths have a value
    for m,b in {'ifT':'(if k == 3 { %s } else { 1 }) == 1'%v,'ifF':'(if k == 3 { 1 } else { %s }) == 1'%v,'orL':'%s == 1 or k == 3'%v,'orR':'k == 3 or %s == 1'%v,'andR':'k != 3 and %s == 1'%v,'imp':'k != 3 implies %s == 1'%v}.items():
        q='exists(k: int32) { k == x and k != 3 and (%s) }'%b
        cf('F_%s_part_%s_req'%(vn,m),q,'0 == 1'); cf('F_%s_part_%s_not'%(vn,m),'','not (%s)'%q); cf('F_%s_part_%s_imp'%(vn,m),'','(%s) implies 0 == 1'%q); th('F_%s_part_%s_ob'%(vn,m),q,'x == 3','let w = obtain(%s); close();'%q)
# 128-bit
S='x: uint128, y: uint128'
for m,(q,g) in {'div':('exists(k: uint128) { k / k == k / k and k == x }','0 == 1'),'eq':('exists(k: uint128) { k == x }','0 == 1'),'mul':('exists(k: uint128) { k * y == x * y }','0 == 1'),'add':('exists(k: uint128) { k + y == x + y }','0 == 1'),'shift':('exists(k: uint128) { k >> 1u128 == x >> 1u128 }','0 == 1'),'cast':('exists(k: uint64) { (k as uint128) == (k as uint128) }','0 == 1'),'lt':('exists(k: uint128) { k <= x }','0 == 1'),'mod':('exists(k: uint128) { k % 7u128 == x % 7u128 }','0 == 1'),'toi':('exists(k: uint128) { to_integer(k) == to_integer(x) }','0 == 1')}.items():
    th('F_128_%s'%m,q,g,'let w = obtain(%s); close();'%q,S); th('F_128_%s_c'%m,q,g,'close();',S); th('F_128_%s_n'%m,'','not (%s)'%q,'close();',S)
    th('T_128_%s'%m,q,'x == x','close();',S)
cf('T_req','exists(k: int32) { k == x and k < 5 }','result == 0'); cf('T_inv','','result == 3','int i = 0; while (i < 3) { i = i + 1; } return i;','by { step(); step(); loop { invariant 0 <= i and i <= 3; invariant exists(k: int32) { k == i }; decreases 3 - i; maintain by { step(); witness(i); close(); } } step(); close(); }')
