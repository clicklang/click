struct S { int *d; };
void swallow(S &h, int *p) noexcept;
int f(S &h, int *p) noexcept {
    int i = 0;
    while (i < 1) {
        i = i + 1;
        swallow(h, p);
    }
    return 0;
}
