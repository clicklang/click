int run(int **z, int *y) { *z = y; free(y); return **z; }
