verifying "a.c";
int32 f(int32 y, int32 k) { requires y == 6 and k == 0; ensures at(statement(0).statement(1).entry, y) == 6; }
