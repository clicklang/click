R='resource wide(data: int64*, occ: int32*, capacity: int32) { owns occ[0..capacity]; forall (k: int32) where 0 <= k and k < capacity { if occ[k] == 0 { owns data[k..k + 1]; } } }\n'
for n in (10,20,40,1000,10000,100000):
  i=n//2; W=f'wide(data, occ, {n})'
  for late in 0,1:
    f=f'w{late}_{n}'
    open(f+'.c','w').write('void nop(void);\nvoid set(long *data, int *occ) { '+'nop(); '*late+f'data[{i}] = 9; }}\n')
    open(f+'.click','w').write(f'verifying "{f}.c";\n'+R+f'extern void nop() {{ ensures 0 == 0; }}\nvoid set(int64* data, int32* occ) {{ owns {W}; requires occ[{i}] == 0; ensures occ[{i}] == 0; }} by {{ '+'step(); '*late+f'unfold({W}); unfold({W}[{i}]); step(); step_until(function.exit); fold({W}[{i}]); fold({W}); close(); }}\n')
