verifying "t.cpp";
int32 f(int32& a, int32& b) { requires &a == &b; owns a; ensures result == 2; }
