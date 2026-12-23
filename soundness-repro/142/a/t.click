verifying "t.c";
contract int32 U(int32 x) { ensures 0 == 1; }
extern int32 ap(int32 (*g)(int32), int32 x) { requires U(g); ensures 0 == 1; }
int32 inc(int32 x) { ensures 0 == 1; }
