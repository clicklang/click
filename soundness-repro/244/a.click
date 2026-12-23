verifying "a.c";
void g(int32* q) { ensures defined(&q[3]); }
int32 f(int32* q) { consumes allocation(q, 4); consumes q[0..1]; ensures result == 7; }
