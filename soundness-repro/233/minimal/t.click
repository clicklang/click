verifying "t.c";
void put(int* p, int v) { owns p[0..1]; ensures p[0] == v; }
int f() { ensures result == 3; }
