import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7702x/'
def w(n,k,base,over,obody,oproof,ucon,uproof='',ub='s.hit(o); return *o;',extra=''):
    open(B+'%s_%s.md'%(k,n),'w').write('''# t

```cpp filename=o.cpp function=top profile=normal_only
struct S { virtual void hit(int* o) noexcept = 0; };
struct T : S { void hit(int* o) noexcept override { %s } };
int use(S& s, int* o) noexcept { %s }
int top(T& t, int* o) noexcept { return use(t, o); }
```

```click
verifying "o.cpp";
authorized resource tok(o: int32*) {}
resource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }
%sextern void S::hit(int* o) { %s }
void T::hit(int* o) { %s }%s
int use(S& s, int* o) { %s }%s
int top(T& t, int* o) { %s }
```

```expect
pass
```
'''%(obody,ub,extra,base,over,oproof,ucon,uproof,ucon))
# base: takes a member and must drop count; override does nothing
w('take','F','owns ctl(o); requires *o > 0; consumes tok(o);','owns ctl(o); requires *o > 0;','return;','','owns ctl(o); consumes tok(o); requires *o == 5; ensures result == 4;')
w('take2','F','owns ctl(o); requires *o > 0; consumes tok(o);','owns ctl(o); requires *o > 0;','return;','','owns ctl(o); consumes tok(o); requires *o == 5; requires count(tok(o)) == 5; ensures result == 4;')
w('take3','F','owns ctl(o); requires *o > 0; consumes tok(o);','owns ctl(o); requires *o > 0;','return;','','owns ctl(o); consumes tok(o); requires *o == 5; ensures result == 4;',' by { step(); have count(tok(o)) == 4; step_until(function.exit); close(); }')
w('taket','T','owns ctl(o); requires *o > 0; consumes tok(o);','owns ctl(o); requires *o > 0; consumes tok(o);','*o = *o - 1;',' by { unfold(ctl(o)); step(); destroy(tok(o)); fold(ctl(o)); step_until(function.exit); close(); }','owns ctl(o); consumes tok(o); requires *o == 5; ensures result == 4;')
w('takedrop','F','owns ctl(o); requires *o > 0; consumes tok(o);','owns ctl(o); requires *o > 0; consumes tok(o);','return;','','owns ctl(o); consumes tok(o); requires *o == 5; ensures result == 4;')
w('auth','F','owns *o; owns authority(tok(o)); consumes tok(o);','owns *o; owns authority(tok(o));','return;','','owns *o; owns authority(tok(o)); consumes tok(o); requires *o == 5; requires count(tok(o)) == 1; ensures count(tok(o)) == 0; ensures result == 5;')
w('blk','F','consumes allocation(o, 4);','owns *o;'.replace('owns *o;','ensures 1 == 1;'),'return;','','owns *o; consumes allocation(o, 4); requires *o == 5; ensures result == 5;')
w('ens','F','owns ctl(o); requires *o > 0; consumes tok(o); ensures *o == old(*o) - 1;','owns ctl(o); requires *o > 0;','return;','','owns ctl(o); consumes tok(o); requires *o == 5; ensures result == 4;')
