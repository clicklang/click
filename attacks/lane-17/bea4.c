int32 f(int32** z, int32* y) { *z = y; free(y); return **z; }
