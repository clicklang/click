void put(int *p);
int *get(void);
int f(int *p, int n) {
    int i = 0;
    int *r = 0;
    int v = 0;
    if (n) {
        while (i < 1) { i = i + 1; put(p); }
    }
    *p = 5;
    r = get();
    v = *p;
    return v;
}
