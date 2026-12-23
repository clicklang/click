int g(const char *a, const char *b) { return a == b; }
int f(void) { return g("ab", "ab"); }
