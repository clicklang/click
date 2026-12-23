s=open('a14.py').read().split("N='int x")
exec(s[0].split("for k,z in")[0])
i='to_integer(i)'; x='to_integer(x)'; j='to_integer(j)'; K='iterations'
for k,z in enumerate([f'invariant {i} == {K}; invariant {x} == {K};',f'invariant x == i; invariant {i} == {K} + 1;',f'invariant x == i; invariant {K} <= 2;',f'invariant x == i; invariant {K} == 0;']): Q(f'v{k}',W,z,R)
exec("N='int x"+s[1].split("for k,(a,b)")[0])
def NQ(a,b,mid,end): return ' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= n; '+a+' decreases n - i; maintain by { step_until(loop(1).entry); loop { invariant 0 <= j and j <= 2; '+b+' decreases 2 - j; } '+mid+' step(); } } '+end+' step_until(function.exit); close(); }'
def H(z): return f'have {z} by {{ close(); }}'
A=f'invariant x == 2 * i; invariant {i} == {K};'; B=f'invariant x == 2 * i + j; invariant {j} == {K};'
for k,(lab,a,b,m,e) in enumerate([('T',A,B,'',''),('T',A,B,H('loop(1).iterations == 2'),H('loop(0).iterations == 3')),('F',A,B,H('loop(1).iterations == 6'),''),('F',A,B,H('loop(1).iterations == 3'),''),('F',A,B,H('loop(1).iterations == '+i),''),('F',A,B,'',H('loop(1).iterations == 2')),('F',A,B,'',H('loop(0).iterations == 2')),('F',A,B,H('loop(0).iterations == '+i),''),('F',A,'invariant x == 2 * i + j; invariant '+i+' == '+K+';','',''),('F','invariant x == 2 * i; invariant '+x+' == '+K+';',B,'',''),('T',A+' invariant '+x+' == 2 * '+K+';',B,'',''),('F',A,'invariant x == 2 * i + j; invariant '+x+' == '+K+';','',''),('F',A,B,H('iterations == 2'),''),('T',A,B,H('iterations == '+i),''),('F',A,B,H('iterations == '+j),'')]):
    P(f'n{k}',N,'requires n == 3;',[(lab,'result == 6')],NQ(a,b,m,e))
