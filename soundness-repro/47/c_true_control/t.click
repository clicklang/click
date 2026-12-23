verifying "t.c";
int32* touch(int32* p, int32** slot) { owns *slot; consumes allocation(p, 4); consumes *p; produces allocation(result, 4); produces *result; }
void idle(int32** slot) { owns *slot; }
int32 g(int32** slot) { owns *slot; ensures result == 0 or result == 7; }
