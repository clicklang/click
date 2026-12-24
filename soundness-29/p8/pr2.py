from b import *
P.clear()
MC='void f(struct s *v, const unsigned char *x) { memcpy(v, x, 8); }\n'; HD='void f(struct s* v, const uint8* x) { owns *v; views x[0..8]; requires x[4] <= 1u8; ensures 0 == 0; } by '
A='(0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) })'
I=f'have {A} by {{ close(); }} instantiate({A}, 4u64); '
p('T_a',MC,HD+'{ step(); '+I+'step_until(function.exit); close(); }\n')
p('T_b',MC,HD+'{ step(); '+I+'close(); }\n')
p('T_c',MC,HD+'{ step(); '+I+'have (v as (uint8*))[4] <= 1u8 by { close(); } step_until(function.exit); close(); }\n')
p('T_d',MC,HD+'{ step_until(function.exit); '+I+'close(); }\n')
MW=CP+f'void f(struct s *v, const unsigned char *x) {{ copy({V}v, x, 8); }}\n'; CE=CC.replace('ensures repre','ensures bytes::equal(d, 0u64, old(s), 0u64, n); ensures repre')
p('T_w',MW,CE+HD+'{ step(); '+I+'step_until(function.exit); close(); }\n')
for n in P:
  r=run(n,'b2'); print(n,r[0],r[1][:500]); print()
