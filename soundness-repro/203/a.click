verifying "a.c";
int32 f(int32 k) { requires 0 <= k and k < 9; ensures at(statement(3).entry, y) == 5; }
