verifying "t.c";
extern int32* fresh_int() { allocates(result, 4); produces *result; ensures result != 0; }
int32* mk(int32** slot) { owns *slot; allocates(result, 4); produces *result; }
int32 g(int32** slot) { owns *slot; ensures result == 0 or result == 7; }
