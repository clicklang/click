verifying "t.cpp";
int32 g(int32& a) { owns a; ensures a == 7; ensures result == 1; }
int32 h(int32 x, int32 y) { ensures result == x; }
int32 f() { ensures result == 7; }
