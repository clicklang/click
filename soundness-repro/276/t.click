verifying "t.c";
int32 f(int32* p, int32* r, int32 a) { consumes *p; consumes *r; requires *p == 0; ensures result == 0; } by { step(); branch ensuring { views *p; owns *q; fact *p == 0; } { true => { step(); } false => { step(); } } step(); have *p == 0 by close(); step_until(function.exit); close(); }
