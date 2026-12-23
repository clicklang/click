verifying "t.cpp";
int f(uint32 n) { requires n == 4u32; ensures result == 2; }
by { step(); loop { invariant i == 4u32; } close(); }
