exec(open('gen.py').read().split('for n in')[0])
for n in (10,100,1000,2000,100000):
  i=n//2; W=f'wide(data, occ, {n})'; o=f'unfold({W}); unfold({W}[{i}]); '; c=f'fold({W}[{i}]); fold({W}); '
  for late in 0,1:
    f=f'g{late}_{n}'
    open(f+'.c','w').write(f'void nop(void);\nvoid set(long *data, int *occ) {{ data[{i}] = 9; }}\nlong g(long *data, int *occ) {{ '+'nop(); '*late+f'data[{i}] = 5; set(data, occ); return data[{i}]; }}\n')
    open(f+'.click','w').write(f'verifying "{f}.c";\n'+R+f'extern void nop() {{ ensures 0 == 0; }}\nvoid set(int64* data, int32* occ) {{ owns {W}; requires occ[{i}] == 0; ensures occ[{i}] == 0; }} by {{ {o}step(); step_until(function.exit); {c}close(); }}\nint64 g(int64* data, int32* occ) {{ owns {W}; requires occ[{i}] == 0; ensures 0 == 0; }} by {{ '+'step(); '*late+f'{o}step(); {c}step(); {o}step_until(function.exit); {c}close(); }}\n')
