S='step_until(function.exit); close();'
C='int f(int n) { int k = 0; while (--n > 0) { k++; } return k; }'
for j,(inv,post) in enumerate([('invariant k == 2 - n; invariant 1 <= n and n <= 2;','have n <= 0; '),('invariant k + n == 2; invariant 1 <= n and n <= 2;','have k + n == 1; '),('invariant k == 2 - n; invariant 1 <= n and n <= 2;','have k == 1; '),('invariant k == 2 - n; invariant 1 <= n; invariant n <= 2;','have n == 0; have k == 1; ')]):
    T(f'wpre{j}',C,'int32 f(int32 n) { requires n == 2; ensures @; } by { step_until(loop(0).entry); loop { '+inv+' decreases n; } '+post+S+' }',[('F2','result == 2'),('T1','result == 1')])
