verifying "b.c";
contract int32 W(int32 n) { ensures 0 == 1; }
int32 apply(int32 (*f)(int32), int32 n) { requires W(f); ensures 0 == 1; }
