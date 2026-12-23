verifying "cyc.c";
contract int32 R(int32 x) { ensures result == x; }
contract int32 U(int32 x) { ensures 0 == 1; }
theorem lift(callback: int32 (*)(int32)) executes callback(int32 x) { requires R(callback); ensures U(callback) by { a(callback); step(U); close(); } }
tactic a(cb: int32 (*)(int32)) { requires R(cb); ensures U(cb); } by { apply(lift(cb)); }
int32 f(int32 x) { ensures result == x; }
int32 use(int32 (*g)(int32), int32 x) { requires U(g); ensures 0 == 1; }
int32 top(int32 x) { ensures 0 == 1; } by { a(&f); step_until(function.exit); close(); }
