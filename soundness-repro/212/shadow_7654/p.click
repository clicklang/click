verifying "p.c";
predicate q(a: int32*, b: int32*) { let a = b; let b = a; b[0] == 1 }
theorem u(a: int32*, b: int32*) { requires q(a, b); ensures b[0] == 1 by { reveal(q(a, b)); close(); } }
void f(int32* p) { owns p[0..1]; requires p[0] == 1; ensures 0 == 1; } by { step(); step(); have q(old(p), p) by { reveal(q(old(p), p)); close(); } apply(u(old(p), p)); have p[0] == 1 by { close(); } close(); }
