int32 f(int32** z, int32* y, int32 n) { int32 i = 0; while (i < 1) { *z = y; i = i + 1; } free(y); return 0; }
