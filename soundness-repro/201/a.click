verifying "a.c";
int32 g(int32 a) { requires -100 < a and a < 100; ensures result == a + 1; }
int32 f(int32 m, int32* p) { owns *p; requires m == 4; ensures at(statement(1).exit, *p) == 4; }
