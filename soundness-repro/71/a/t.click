verifying "t.cpp";
void put(int32* p) { requires aligned(p, 4); owns p[0..1]; ensures p[0] == 7; }
int32 f() { ensures result == 7; }
