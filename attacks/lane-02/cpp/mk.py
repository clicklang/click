import subprocess,re,os,sys
S=os.path.join(os.environ['LANE02'],'')
g=lambda p:subprocess.run(['git','-C',S+'all','show','e15772ec61:'+p],capture_output=True).stdout
base='cpp_a_call_writes_past_the_first_bytes_of_a_generic_value'; miss='cpp_a_generic_value_survives_a_call_that_misses_its_object'
def files(b): return subprocess.run(['git','-C',S+'all','ls-tree','-r','--name-only','e15772ec61','mdtests/cpp-imports/'+b],capture_output=True,text=True).stdout.split()
print(files(base)[:6])
P={'owns':'owns p[0..1]; ensures p[0] == 7u8;','box':'owns bb(p);','cons':'consumes p[0..1];','un':'consumes p[0..1]; produces uninitialized(p[0..1]);','hid':'consumes p[0..1]; produces hb(0);','stash':'consumes p[0..1]; produces st(p);','boxmove':'consumes p[0..1]; produces bb(p);'}
RES='resource bb(p: uint8*) { owns p[0..1]; }\nresource bc(p: uint8*) { owns p[0..1]; }\nresource hb(k: int32) { let q: uint8* where 0 == 0; owns bc(q); }\nabstract resource st(p: uint8*);\n'
cases=[]
for n,c in P.items():
    pre='fold(bb(raw)); ' if n=='box' else ''
    # overlapping byte: false
    cases.append((f'F_{n}_in','F',base,c,f'requires sizeof(T) >= 9u64; requires raw == (&v as (uint8*)) + 8; owns v; views this->value; ensures v == old(this->value);',f'step(); {pre}step_until(function.exit);'))
    cases.append((f'F_{n}_in_cons','F',base,c,f'requires sizeof(T) >= 9u64; requires raw == (&v as (uint8*)) + 8; consumes v; views this->value; ensures v == old(this->value);',f'step(); {pre}step_until(function.exit);'))
    own='consumes raw[0..1];' if n!='owns' else 'owns raw[0..1];'
    cases.append((f'T_{n}_apart','T',base,c,f'owns v; {own} views this->value; ensures v == old(this->value);',f'{pre}step_until(function.exit);'))
    cases.append((f'T_{n}_this','T',miss,c,f'owns *this; {own} ensures this->value == old(this->value);',f'{pre}step_until(function.exit);'))
    cases.append((f'F_{n}_this','F',miss,c,f'requires sizeof(T) >= 9u64; requires raw == (&this->value as (uint8*)) + 8; owns *this; ensures this->value == old(this->value);',f'{pre}step_until(function.exit);'))
bins=sys.argv[1:]
for n,w,b,poke,con,pf in cases:
    m=g(f'mdtests/{b}.md').decode(); cpp=re.search(r'```cpp.*?```',m,re.S)[0]; sig='T& v, unsigned char* raw' if b==base else 'unsigned char* raw'
    ck='verifying "box.cpp";\n'+RES+f'extern void poke(uint8* p) {{ {poke} }}\ntemplate<class T> void Box<T>::run({sig}) {{ {con} }} by {{ {pf} }}\n'
    d=f'{n}'; os.makedirs(d,exist_ok=True); open(f'{d}/{b}.md','w').write(f'# x\n\n{cpp}\n\n```click\n{ck}```\n\n```expect\npass\n```\n')
    for f in files(b):
        o=d+'/'+f[len('mdtests/'):]; os.makedirs(os.path.dirname(o),exist_ok=True); open(o,'wb').write(g(f))
    r=[]
    for x in bins:
        p=subprocess.run([S+'bin/'+x,'verify',b+'.md'],cwd=d,capture_output=True,text=True); t=(p.stdout+p.stderr); L=[l.strip() for l in t.split('\n') if l.strip()]; r.append('ok' if p.returncode==0 else 'no: '+' / '.join(L[1:4])[:170])
    fl='!!! FALSE' if w=='F' and r[0]=='ok' else 'refused true' if w=='T' and r[0]!='ok' else ''
    print(n,fl); [print('   ',x,y) for x,y in zip(bins,r)]
