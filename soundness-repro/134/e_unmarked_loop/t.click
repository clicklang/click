verifying "t.cpp";
int f(uint32 n) diverges { requires n == 4u32; ensures result == 2; }
by { step(); loop { invariant i == 4u32; initialize by close(); maintain by { step(); } } close(); }
