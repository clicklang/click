s=open('a14.py').read().split("N='int x")
exec(s[0].split("for k,z in")[0])
i='to_integer(i)'; x='to_integer(x)'; j='to_integer(j)'
K0='loop(0).iterations'; K1='loop(1).iterations'
for k,z in enumerate([f'invariant {K0} == {i} and {x} == {K0};',f'invariant {x} == {K0} and x == i; invariant {K0} <= 3;',f'invariant {x} == {K0} and x == i; invariant {K0} <= 2;',f'invariant {x} + 1 == {K0} or i == 0;',f'invariant x == i; invariant {K0} == 0;']): Q(f'v{k}',W,z,R)
exec("N='int x"+s[1].split("for k,(a,b)")[0])
for k,(a,b) in enumerate([(f'invariant x == 2 * i; invariant {i} == {K0};',f'invariant x == 2 * i + j; invariant {j} == {K1};'),(f'invariant x == 2 * i; invariant {i} == {K0};',f'invariant x == 2 * i + j; invariant {i} == {K0};'),(f'invariant x == 2 * i; invariant {i} == {K0};',f'invariant x == 2 * i + j; invariant {i} == {K1};'),(f'invariant x == 2 * i; invariant {i} == {K0};',f'invariant x == 2 * i + j; invariant {j} == {K0};'),(f'invariant x == 2 * i; invariant {x} == {K1};',f'invariant x == 2 * i + j; invariant {j} == {K1};'),(f'invariant x == 2 * i; invariant {x} == 2 * {K0};',f'invariant x == 2 * i + j; invariant {x} == 2 * {K0} + {K1};'),(f'invariant x == 2 * i;',f'invariant x == 2 * i + j; invariant {x} == {K1};')]):
    P(f'n{k}',N,'requires n == 3;',R2+[('F6','6 == 6 and '+K1+' == 6'),('F9',K0+' == 2'),('T9',K0+' == 3')],NP(a,b))
