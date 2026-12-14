int g(int x) noexcept {
    goto done;
done:
    return x;
}
int f(int x) noexcept { return g(x); }
