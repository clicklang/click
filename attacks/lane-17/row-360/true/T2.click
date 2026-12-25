verifying "T2.c";
resource guarded(p: int32*) { owns *p; }
int32 top(int32* s) { owns guarded(s); ensures result == 0; }
