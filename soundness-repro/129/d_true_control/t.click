verifying "t.cpp";
void f(int32* p) { owns p[0..4]; ensures p[0] == 1; ensures p[3] == 1; }
