s=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_83rs.py').read().split("T='by")[0].replace('83rs/','7723r/'); exec(s)
def h(n,body,good,bad):
    for k,v in (('T',good),('F',bad)): p(n,k,'pub fn f(g: i32) -> i32 { %s }\n'%body,'fn a::f(g: i32) -> i32 { requires g == 1; ensures result == %d; }\n'%v,res='')
h('par','{ let g = 7; let _ = g; } g',1,7); h('loc','let y = g; { let y = 7; let _ = y; } y',1,7); h('sh','let y = g; let y = y + 1; y',2,1); h('if','let y = g; if y == 1 { let y = 7; let _z = y; } y',1,7); h('mut','let mut y = g; { let mut y = 7; y += 1; let _z = y; } y += 3; y',4,11); h('wh','let y = g; let mut n = 0; while n < 1 { let y = 7; n += y; } y',1,7)
for j in range(1,6):
    for k,v in (('T',1),('F',7)): p('hv%d'%j,k,'pub fn f(g: i32) -> i32 { let mut k = 0; { let g = 7; k = g; } k = 4; let r = k; g + r - r }\n','fn a::f(g: i32) -> i32 { requires g == 1; ensures 1 == 1; } by { %shave g == %d by { close(); } step_until(function.exit); close(); }\n'%('step(); '*j,v),res='')
