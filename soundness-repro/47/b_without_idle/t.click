verifying "t.c";
int32* touch(int32* p, int32** slot) { owns *slot; consumes allocation(p, 4); consumes *p; produces allocation(result, 4); produces *result; }
int32 g(int32** slot) { owns *slot; ensures result == 0; }
