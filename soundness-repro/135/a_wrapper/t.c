void poke(int* pool, int* q) { q[0] = 9; }
int f(int* pool, int* p) {
    p[0] = 7;
    poke(pool, p);
    return p[0];
}
int life(void) {
    int pool;
    int x;
    int r;
    pool = 0;
    x = 0;
    r = f(&pool, &x);
    return r;
}
