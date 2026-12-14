int g(int x) {
    void *addr = &&done;
    if (x) { (void)"}"; }
    goto *addr;
done:
    return x;
}
int f(int x) { return g(x); }
