int32* f(int32* p) { free(p); int32* q = malloc(4); if (q == 0) { return 0; } *q = 1; return q; }
