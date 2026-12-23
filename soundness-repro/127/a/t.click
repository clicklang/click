verifying "t.c";
int f(int k) { ensures forall (result: int32) { result == k }; } by { step_until(function.exit); close(); }
