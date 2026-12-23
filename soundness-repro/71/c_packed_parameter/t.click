verifying "t.cpp";
void put(int32* p) { requires aligned(p, 8); owns p[0..1]; }
void f(int32* q) { owns q[0..1]; }
