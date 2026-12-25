from go import go
B='(p as (uint8 *))'; W='sizeof(Option<T>)'
u=lambda a,b:f'uninitialized({B}[{a}..{b}])'
r=lambda a,b:f'{B}[{a}..{b}]'
C=lambda *x:' '.join(f'consumes {i};' for i in x)
P=lambda *x:' '.join(f'produces {i};' for i in x)
for ex in [f'requires {W} == 16;',f'requires {W} == 8;',f'requires {W} >= 16;']:
  T=[C(u(8,W))+P(u(8,16)),C(u(8,16))+P(u(8,W)),C(u(8,16))+P(u(8,12),u(12,16)),C(u(8,12),u(12,16))+P(u(8,16)),
     C('*p')+P(u(0,W)),C(u(0,W))+P(u(0,16)),C(u(0,16))+P(u(0,W)),C(r(0,16))+P(r(0,8),u(8,16)),C(u(0,16))+P(u(0,8),u(8,16)),
     C('*p')+P(r(0,8))+' '+P(u(8,W)), C(u(1,W))+P(u(1,16)), C(u(8,W))+P(u(8,12),u(12,W))]
  if '== 8' in ex: T=[C('*p')+P(r(0,8)),C(u(4,8))+P(u(4,W)),C(u(4,W))+P(u(4,8)),C(u(4,8))+P(u(4,6),u(6,8)),C('*p')+P(r(0,4),u(4,8))]
  for c in T: go('Option<T>','','',ex,take=ex+' '+c,extra=ex,end='get(&a)')
