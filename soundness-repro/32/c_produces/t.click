verifying "t.c";
extern int32* fresh_int() { allocates(result, 4); produces *result; ensures result != 0; }
int32* mk(int32** slot) { owns *slot; produces allocation(result, 4); produces *result; }
int32 g(int32** slot) { owns *slot; ensures result == 0; }
