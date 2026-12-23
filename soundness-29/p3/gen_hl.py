import os
O='/tmp/claude-0/s/559362094638/scratchpad/p3/7699/'
def m(n,t,body,k,pre='',use='int use(Box<int>& b) noexcept { return 1; }',uk='int32 use(Box<int>& b) { owns b; ensures result == 1; }',fl='T value; T other;'):
    open(O+'%s_%s.md'%(t,n),'w').write('# t\n\n```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>\n%stemplate<class T> struct Box { %s\n%s };\n%s\n```\n\n```click\nverifying "box.cpp";\n%s\n%s\n```\n\n```expect\npass\n```\n'%(pre,fl,body,use,k,uk))
E='void %s() noexcept { return; }\n'
U=lambda f,a='2':dict(use='int use(Box<int>& b) noexcept { b.%s(%s); return 1; }'%(f,a))
C=lambda n,c:'template<class T> void Box<T>::%s() { %s }\n'%(n,c)
SK=E%'sink'+E%'sinko'+E%'give'+E%'giveo'+E%'lend'+E%'look'+E%'lookw'+E%'whole'+E%'sinkw'+E%'givew'
SC=C('sink','consumes this->value;')+C('sinko','consumes this->other;')+C('give','produces this->value;')+C('giveo','produces this->other;')+C('lend','owns this->value;')+C('look','views this->value;')+C('lookw','views *this;')+C('whole','owns *this;')+C('sinkw','consumes *this;')+C('givew','produces *this;')
# straight-line: contract of run; body calls. give is sound only where value missing -> producing a dup: contracts of give are unproven bodies (they'd fail) so mark extern-like via require
