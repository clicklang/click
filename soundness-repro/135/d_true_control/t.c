void poke(int* pool, int* q) { q[0] = 9; }
int f(int* pool, int* p) {
    p[0] = 7;
    poke(pool, p);
    return p[0];
}
