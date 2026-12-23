verifying "t.c";
int f(int k) { requires k == 7; ensures (let z: int32 = 5; z) == 5; ensures result == 7; } by { step_until(function.exit); close(); }
