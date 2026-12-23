verifying "t.c";
int32 f(int32 *p, int32 a, int32 b, int32 x) { views p[0..4]; requires 0 <= a and a <= 4 and 0 <= b and b <= 4; ensures result == 1; } by { branch ensuring { views p[a..b]; } { true => { step(); } false => { step(); } } step_until(function.exit); close(); }
int32 run() { ensures result == 1; }
