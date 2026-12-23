verifying "t.c";
int f(int k) { ensures forall (z: int32) { z == k }; } by { step_until(function.exit); close(); }
