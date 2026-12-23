verifying "t.c";
void drop(int32* p) { consumes *p; consumes allocation(p, 4); }
