from b import *
import b
MC='int f(struct s *v, const unsigned char *x) { memcpy(v, x, 8); return v->b; }\n'; HD='int32 f(struct s* v, const uint8* x) { owns *v; views x[0..8]; requires x[4] <= 1u8; ensures result <= 1; } by '
P.clear()
I="have (0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) } ) by { close(); } instantiate((0u64..8u64).all(|k| { (v as (uint8*))[0u64 + k] == old(x[0u64 + k]) }), 4u64);"
W="have bytes::equal(v as (uint8*), 0u64, old(x), 0u64, 8u64) by { close(); } reveal(bytes::equal(v as (uint8*), 0u64, old(x), 0u64, 8u64)); "+I[I.index("instantiate"):]
MW=CP+f'int f(struct s *v, const unsigned char *x) {{ copy({V}v, x, 8); return v->b; }}\n'; HW=CC+HD
p('T_w1',MW,HW+'{ step(); '+I+' step(); close(); }\n')
p('T_w2',MW,HW+'{ step(); have representation((v as (uint8*))[0..8]) == old(representation(x[0..8])) by { close(); } have (v as (uint8*))[4] == old(x[4]) by { close(); } step(); close(); }\n')
CE=CC.replace('ensures repre','ensures bytes::equal(d, 0u64, old(s), 0u64, n); ensures repre')
p('T_w3',MW,CE+HD+'{ step(); '+I+' step(); close(); }\n')
if __name__=='__main__':
  for n in P:
    r=run(n,'b2'); print(n,r[0],r[1][:900]); print()
