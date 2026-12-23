verifying "t.c";
contract int32 U(int32 x) { ensures result == 3; }
extern int32 ap(int32 (*g)(int32), int32 x) { requires U(g); ensures result == 3; }
int32 three(int32 x) { ensures result == 3; }
int32 inc(int32 x) { ensures result == 3; }
