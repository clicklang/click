verifying "t.c";
int f(int k) { requires k == 7; ensures (let result: int32 = 5; result) == 7; } by { step_until(function.exit); close(); }
