B='/tmp/claude-0/s/559362094638/scratchpad/p3/7702y/'
AU='authorized resource tok(o: int32*) {}\nresource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }\nabstract resource tk(o: int32*);\nresource h(o: int32*) { owns tok(o); }\nresource hb(o: int32*) { owns allocation(o, 4); }\n'
def w(n,k,base,over,body='return;',proof='',ens='1 == 1',req='*o == 5',own='owns *o;'):
    open(B+'%s_%s.md'%(k,n),'w').write('''# t

```cpp filename=o.cpp function=top profile=normal_only
struct S { virtual void hit(int* o) noexcept = 0; };
struct T : S { void hit(int* o) noexcept override { %s } };
int use(S& s, int* o) noexcept { s.hit(o); return 1; }
int top(T& t, int* o) noexcept { return use(t, o); }
```

```click
verifying "o.cpp";
%sextern void S::hit(int* o) { %s }
void T::hit(int* o) { %s }%s
extern int use(S& s, int* o) { requires o == o; ensures result == 1; }
int top(T& t, int* o) { requires o == o; ensures result == 1; }
```

```expect
pass
```
'''%(body,AU,base,over,proof))
for nm,x,k in (('tok','tok(o)','F'),('tk','tk(o)','T'),('h','h(o)','F'),('hb','hb(o)','F'),('blk','allocation(o, 4)','F')):
    w('in_'+nm,k,'consumes %s; ensures o == o;'%x,'ensures o == o;'); w('ctlin_'+nm,k,'owns ctl(o); consumes %s;'%x,'owns ctl(o);'); w('ens_'+nm,k,'consumes %s;'%x,'ensures 1 == 1;'); w('own_'+nm,'T','owns %s;'%x,'ensures 1 == 1;'); w('empty_'+nm,k,'consumes %s;'%x,''); w('req_'+nm,k,'consumes %s;'%x,'requires o == o;'); w('tkin_'+nm,k,'owns tk(o); consumes %s;'%x if nm!='tk' else 'consumes 2 of tk(o);','owns tk(o);' if nm!='tk' else 'consumes tk(o);')
