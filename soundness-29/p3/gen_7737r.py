import json,os,shutil
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7737r/'
def z(k,n,s,click,roots=('f',)):
    d=B+k+'_'+n; os.makedirs(d,exist_ok=True); open(d+'/lib.rs','w').write(s); open(d+'/p.click','w').write('verifying "lib.rs";\n'+click)
    json.dump({"units":{"u":{"language":"rust","sources":{"lib.rs":{}},"crate":{"name":"u","edition":"2024","features":[],"roots":["u::"+x for x in roots],"files":["lib.rs"]}}}},open(d+'/click.project.json','w'))
def t(n,body,T=(),F=(),sig='x: i32, y: i32',req='x == 1 and y == 3',csig=None):
    src='pub fn f(%s) -> i32 { %s }\n'%(sig,body)
    for k,cl in (('T',T),('F',F)):
        for j,c in enumerate(cl):
            z(k,'%s_%d'%(n,j),src,'fn u::f(%s) -> i32 { requires %s; ensures %s; }\n'%(csig or sig,req,c))
E_='at(statement(%d).%s, x) == %d'
t('sh','let x = x + 1; let z = x + y; z',['result == x + 4','x == 1',E_%(0,'exit',2),E_%(1,'entry',2),E_%(1,'exit',2),E_%(0,'entry',1),'at(function.entry, x) == 1','old(x) == 1'],['x == 2',E_%(1,'entry',1),E_%(0,'exit',1),E_%(0,'entry',2),'at(function.entry, x) == 2','old(x) == 2','result == x + 3'])
t('nb','let z = { let x = 5; x + y }; let w = x + z; w',['result == 9',E_%(1,'entry',1),E_%(1,'exit',1)],[E_%(1,'entry',5),E_%(1,'exit',5),E_%(0,'exit',5),'x == 5','result == 13'])
t('two','let x = x + 1; let x = x * 10; let z = x; z',['result == 20',E_%(1,'entry',2),E_%(2,'entry',20),E_%(2,'exit',20)],[E_%(1,'entry',1),E_%(2,'entry',1),E_%(2,'entry',2),E_%(1,'entry',20)])
t('sw','let (x, y) = (y, x); let z = x - y; z',['result == 2',E_%(1,'entry',3)],[E_%(1,'entry',1),'result == y - x + 1','x == 3','at(statement(1).entry, y) == 3'])
t('late','let z = x; let x = z + 7; let w = x + z; w',['result == 9',E_%(1,'entry',1),E_%(2,'entry',8)],[E_%(1,'entry',8),E_%(2,'entry',1),E_%(0,'exit',8)])
t('br','let r; if y == 3 { let x = 9; r = x; } else { r = x; } let w = r + x; w',['result == 10','at(statement(2).entry, x) == 1'],['at(statement(2).entry, x) == 9','at(statement(1).exit, x) == 9','result == 18'])
t('mut','x = x + 1; let z = x; let x = 50; let w = x + z; w',['result == 52',E_%(1,'entry',2),E_%(3,'entry',50)],[E_%(1,'entry',1),E_%(1,'entry',50),E_%(3,'entry',2),E_%(2,'entry',50)],sig='mut x: i32, y: i32',csig='x: i32, y: i32')
t('mutf','let x = x; let mut x = x; x += 4; let w = x; w',['result == 5',E_%(3,'entry',5),E_%(2,'entry',1)],[E_%(3,'entry',1),'x == 5'])
t('ty','let x = x as i64 + 1; let w = (x as i32) + 0; w',['result == 2'],['at(statement(1).entry, x) == 1','result == 1'])
t('ref','let x = &y; let w = *x; w',['result == 3','x == 1'],['x == 3','result == x',E_%(1,'entry',1)])
t('clo','let g = |x: i32| x + 1; let w = g(5); w + x',['result == 7',E_%(2,'entry',1)],[E_%(2,'entry',5),'result == 11','x == 5'])
t('opt','match x { 1 => { let x = 30; x } x => x }',['result == 30','x == 1'],['x == 30','result == 1'])
t('iflet','let r = if let Some(x) = o { x } else { 0 }; r + x',[],['o == Some(8) implies result == 16','o == Some(8) implies x == 8'],sig='x: i32, o: Option<i32>',req='x == 1')
t('ylet','let y = x; let x = y + 1; let w = x + y; w',['result == 3','at(statement(2).entry, y) == 1','y == 3'],['y == 1','at(statement(2).entry, y) == 3','at(statement(1).entry, y) == 3'])
t('loop','let mut i = 0; while i < 2 { let x = i; i = x + 1; } let w = i + x; w',['result == 3','at(statement(2).entry, x) == 1'],['at(statement(2).entry, x) == 0','at(statement(2).entry, x) == 2'])
