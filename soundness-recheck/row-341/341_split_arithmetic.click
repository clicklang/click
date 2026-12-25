verifying "341_split_arithmetic.c";
int32 f(int32 i, int32 j) { requires i == 8 and j == -1; ensures defined((g + j) + i); ensures not defined(g + j); }
