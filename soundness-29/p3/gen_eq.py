exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
src=open('/tmp/claude-0/s/559362094638/scratchpad/p3/eq/e.c').read()
import re
for n in ('f','f2','f3','f4'):
    m=re.search(r'int %s\(void\) \{.*\}'%n,src).group(0)
    cfd('7678e','F_'+n,'int g(int *p) { return *p; }\n'+m+'\n','int32 g(int32* p) { views p[0..1]; ensures result == *p; }\nint32 %s() { ensures result == 5; }\n'%n)
