import json,os
H='''pub struct Cell { pub value: u32 }
pub fn eat(b: Box<u32>) -> u32 { *b }
pub fn same(b: Box<u32>) -> Box<u32> { b }
'''
HK='''fn CR::eat(b: Box<u32>) -> u32 {
    consumes allocation(b, 4);
    consumes *b;
    ensures result == old(*b);
}
fn CR::same(b: Box<u32>) -> Box<u32> {
    consumes allocation(b, 4);
    consumes *b;
    requires b != 0;
    requires aligned(b, 4);
    produces allocation(result, 4);
    produces *result;
    ensures result != 0;
    ensures aligned(result, 4);
    ensures *result == old(*b);
}
'''
W='invariant i <= 3u32; decreases 3u32 - i;'
P={ # name: (body, result expr, wrong expr, extra invariants, resources kept by the loop)
'local':('let mut i = 0u32; let mut s = 0u32; while i < 3 { let b = Box::new(i); s = *b; i += 1; } s','2u32','3u32','invariant i == 0u32 or s + 1u32 == i;'),
'dropnew':('let mut i = 0u32; let mut b = Box::new(0u32); while i < 3 { drop(b); i += 1; b = Box::new(i); } *b','3u32','2u32','invariant *b == i;'),
'assign':('let mut i = 0u32; let mut b = Box::new(0u32); while i < 3 { i += 1; let c = Box::new(i); drop(b); b = c; } *b', '3u32', '0u32', 'invariant *b == i;'),
'write':('let mut i = 0u32; let mut b = Box::new(0u32); while i < 3 { i += 1; *b = i; } *b','3u32','2u32','invariant *b == i;'),
'eatnew':('let mut i = 0u32; let mut b = Box::new(0u32); while i < 3 { let v = eat(b); i += 1; b = Box::new(v + 1); } *b','3u32','4u32','invariant *b == i;'),
'through':('let mut i = 0u32; let mut b = Box::new(7u32); while i < 3 { b = same(b); i += 1; } *b','7u32','0u32','invariant *b == 7u32;'),
'uninit':('let mut i = 0u32; let mut s = 0u32; let mut b; while i < 3 { b = Box::new(i); s = eat(b); i += 1; } s','2u32','0u32','invariant i == 0u32 or s + 1u32 == i;'),
'carry':('let mut i = 0u32; let mut b = Box::new(5u32); while i < 3 { let c = b; i += 1; b = c; } *b','5u32','6u32','invariant *b == 5u32;'),
'nested':('let mut i = 0u32; let mut s = 0u32; while i < 3 { let mut j = 0u32; while j < 2 { let b = Box::new(j); s = eat(b); j += 1; } i += 1; } s','1u32','0u32',None),
'brk':('let mut i = 0u32; let mut s = 0u32; loop { if i >= 3 { let b = Box::new(i); s = *b; break; } let c = Box::new(i); s = *c; i += 1; } s', '3u32', '0u32', ''),
'brkval':('let mut i = 0u32; let b = loop { if i >= 3 { break Box::new(i); } let c = Box::new(i); drop(c); i += 1; }; *b', '3u32', '2u32', ''),
'brkgone':('let mut i = 0u32; let mut b = Box::new(0u32); while i < 9 { drop(b); if i >= 3 { break; } i += 1; b = Box::new(i); } i', '3u32', '2u32', ''),
'brkeat':('let mut i = 0u32; let mut s = 0u32; let mut b = Box::new(0u32); while i < 9 { let v = eat(b); if v >= 3 { s = v; break; } i += 1; b = Box::new(i); } s', '3u32', '4u32', 'invariant *b == i;'),
'label':("let mut i = 0u32; let mut s = 0u32; 'o: while i < 3 { let mut j = 0u32; while j < 2 { let b = Box::new(9u32); if i == 1 { s = *b; break 'o; } j += 1; } i += 1; } s",'9u32','0u32',None),
'cont':('let mut i = 0u32; let mut s = 0u32; while i < 3 { let b = Box::new(i); i += 1; if i == 1 { continue; } s = eat(b); } s','2u32','1u32','invariant i <= 1u32 or s + 1u32 == i;'),
'ret':('let mut i = 0u32; while i < 3 { let b = Box::new(i); if i == 2 { return eat(b); } i += 1; } 0','2u32','0u32','invariant i <= 2u32;'),
'cell':('let mut i = 0u32; let mut b = Box::new(Cell { value: 0 }); while i < 3 { i += 1; drop(b); b = Box::new(Cell { value: i }); } b.value', '3u32', '0u32', 'invariant b.value == i;'),
'opt':('let mut i = 0u32; let mut s = 0u32; while i < 3 { let o = if i == 2 { Some(Box::new(i)) } else { None }; match o { Some(b) => { s = *b; } None => { } } i += 1; } s','2u32','0u32',None),
'take':('let mut i = 0u32; let mut s = 0u32; let mut o = Some(Box::new(8u32)); while i < 3 { if let Some(b) = o.take() { s = *b; } i += 1; } s','8u32','0u32',None),
'refr':('let mut i = 0u32; let mut b = Box::new(0u32); { let r = &mut b; while i < 3 { i += 1; **r = i; } } *b', '3u32', '0u32', 'invariant *b == i;'),
'swap':('let mut i = 0u32; let mut a = Box::new(1u32); let mut b = Box::new(2u32); while i < 2 { let t = a; a = b; b = t; i += 1; } eat(b) + eat(a)','3u32','4u32',None),
}
P.update({
'gone':('let mut i = 0u32; let mut b = Box::new(0u32); while i < 3 { drop(b); i += 1; b = Box::new(i); } drop(b); i','3u32','2u32',''),
'late':('let mut i = 0u32; let mut s = 0u32; let mut b; while i < 3 { b = Box::new(i); s = *b; drop(b); i += 1; } b = Box::new(s); *b','2u32','3u32','invariant i == 0u32 or s + 1u32 == i;'),
'two':('let mut i = 0u32; let mut a = Box::new(0u32); let mut b = Box::new(0u32); while i < 3 { let t = a; i += 1; a = Box::new(i); drop(b); b = t; } eat(a) + eat(b)','5u32','6u32','invariant *a == i; invariant i == 0u32 or *b + 1u32 == i;'),
'nestgone':('let mut i = 0u32; let mut b = Box::new(1u32); while i < 3 { let mut j = 0u32; while j < 2 { let v = eat(b); b = Box::new(v); j += 1; } i += 1; } *b','1u32','0u32','invariant *b == 1u32;'),
'condmove':('let mut i = 0u32; let mut b = Box::new(4u32); while i < 3 { if i == 1 { drop(b); b = Box::new(4u32); } i += 1; } *b','4u32','0u32','invariant *b == 4u32;'),
})
t=open('truth','w')
for n,(b,ok,bad,inv) in P.items():
  for good,claim in ((1,ok),(0,bad)):
    d=f'{n}_{good}'; os.makedirs(d,exist_ok=True); cr='p'
    open(d+'/p.rs','w').write(H+'pub fn f() -> u32 {\n    '+b.replace('; ',';\n    ')+'\n}\n')
    i=inv if inv is not None else ''
    if n in('nested','label','nestgone'): lp=f'loop {{ {W} {i}\n        maintain by {{ step_until(loop(1).entry); loop {{ invariant i < 3u32; invariant j <= 2u32; {i} decreases 2u32 - j; }} }}\n    }}'
    else: lp=f'loop {{ {W} {i} }}'
    own='owns Box<u32>(b);' 
    ens=f'fn CR::f() -> u32 {{\n    ensures result == {claim};\n}}'
    V={'a':f' by {{\n    step_until(loop(0).entry);\n    {lp}\n    step_until(function.exit);\n    close();\n}}\n','c':f' by {{\n    step_until(loop(0).entry);\n    {lp}\n}}\n','d':'\n'}
    if i: V['b']=f' by {{\n    step_until(loop(0).entry);\n    loop {{ {W} }}\n    step_until(function.exit);\n    close();\n}}\n'
    for v,p in V.items(): open(f'{d}/{v}.click','w').write(('verifying "p.rs";\n'+HK+ens+p).replace('CR::',''))
    json.dump({'units':{'p':{'language':'rust','sources':{'p.rs':{}}}}},open(d+'/click.project.json','w'))
    t.write(f'{d} {good} loop {n} x\n')
