import re
exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_hl.py').read().split('# straight-line')[0])
_m=m
O=O.replace('/7699/','/7699d/'); os.makedirs(O,exist_ok=True)
def m(n,t,body,k,**kw):
    for f in ['sinko','sinkw','sink','lookw','look','lend','whole','half']:
        if not re.search(r'(?<!void )\b%s\(\);'%f,body): k=re.sub(r'template<class T> void Box<T>::%s\(\) \{[^}]*\}\n'%f,'',k)
    _m(n,t,body,k,**kw)
# give-type contracts are proved false alone, so tests use only lend/consume with true bodies
L='''void run(int n) noexcept { int i = 0; while (i < n) { %s i = i + 1; } %s }
'''
def lp(n,t,b,inv,own='owns *this;',post='return;',ct='owns *this;',pf='step_until(function.exit); close();',pre='step();'):
    m(n,t,SK+L%(b,post),SC+'template<class T> void Box<T>::run(int n) { %s requires 0 <= n and n <= 5; } by { %s loop { %s %s invariant 0 <= i and i <= n; decreases n - i; } %s }\n'%(ct,pre,own,inv,pf),**U('run'))
SC=SC.replace(C('give','produces this->value;'),'').replace(C('giveo','produces this->other;'),'').replace(C('givew','produces *this;'),''); SK=SK.replace(E%'giveo','').replace(E%'givew','').replace(E%'give','')
OV=dict(own='owns this->value; owns this->other;')

def pl(n,t,first,b,own,ct,post='return;'):
    m(n,t,SK+'void run(int n) noexcept { int i = 0; %s while (i < n) { %s i = i + 1; } %s }\n'%(first,b,post),SC+'template<class T> void Box<T>::run(int n) { %s requires 0 <= n and n <= 5; } by { step(); %s loop { %s invariant 0 <= i and i <= n; decreases n - i; } step_until(function.exit); close(); }\n'%(ct,'step();'*first.count(';'),own),**U('run'))
CT='consumes *this;'
0 and pl('h_o','F','sink();','sinko();','',CT); pl('h_o2','F','sink();','sinko();','owns this->other;',CT); pl('h_lend','T','sink();','','',CT); pl('h_v','F','sink();','lend();','',CT); pl('h_sw','F','sinko();','sink();','',CT); pl('h_two','F','sinko();','if (i == 1) { sink(); }','',CT); pl('h_whole','F','','sink();','owns *this;',CT,'sinko(); return;'); pl('h_part','F','sink();','sink();','owns *this;',CT); pl('h_ret','F','sink();','','owns *this;','owns *this;'); pl('h_retx','F','sink();','','','owns *this;')
# nested loop
B='void run(int n) noexcept { int i = 0; while (i < n) { int j = 0; while (j < n) { %s j = j + 1; } %s i = i + 1; } return; }\n'
def nl(n,t,a,b,o1='owns *this;',o2='owns *this;'):
    m(n,t,SK+B%(a,b),SC+'template<class T> void Box<T>::run(int n) { owns *this; requires 0 <= n and n <= 5; } by { step(); loop { %s invariant 0 <= i and i <= n; decreases n - i; maintain by { step(); loop { %s invariant 0 <= i and i < n; invariant 0 <= j and j <= n; decreases n - j; } step(); close(); } } step_until(function.exit); close(); }\n'%(o1,o2),**U('run'))
nl('n_ok','T','lend();','lend();'); nl('n_in','F','sink();',''); nl('n_out','F','','sink();'); nl('n_part','F','sink();','','owns *this;','owns this->other;'); nl('n_cross','F','','sinko();','owns *this;','owns this->value;')
# nested templates
N='template<class T> struct In { T a; T b; void take() noexcept { return; } void lend() noexcept { return; } };\n'; NK='template<class T> void In<T>::take() { consumes this->a; }\ntemplate<class T> void In<T>::lend() { owns this->a; }\n'
for n,t,b,ct in [('q_take','F','while (i < n) { x.take(); i = i + 1; }','owns *this;'),('q_lend','T','while (i < n) { x.lend(); i = i + 1; }','owns *this;'),('q_s','F','x.take();','owns *this;'),('q_ss','F','x.take(); x.take();','consumes *this;')]:
    lo='loop { owns *this; invariant 0 <= i and i <= n; decreases n - i; } ' if 'while' in b else ''
    k=NK if 0 else ('template<class T> void In<T>::%s() { %s this->a; }\n'%(('lend','owns') if 'lend' in b else ('take','consumes')))
    _m(n,t,'void run(int n) noexcept { int i = 0; %s return; }\n'%b,k+'template<class T> void Box<T>::run(int n) { %s requires 0 <= n and n <= 5; } by { step(); %sstep_until(function.exit); close(); }\n'%(ct,lo),pre=N,fl='In<T> x; T other;',**U('run'))
