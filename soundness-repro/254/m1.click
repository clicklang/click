verifying "m.c";
int32 f(int32 p) { ensures p != 0 implies result == 0; } by { loop { decreases 1; maintain by { step(); branch { true => { step(); } false => { finish(); step_until(function.exit); close(); } } } } step_until(function.exit); close(); }
