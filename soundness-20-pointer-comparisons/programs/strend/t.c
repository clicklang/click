int f(const unsigned char *s, int n) { const unsigned char *e = s + n; int i = 0; while (i < n) { if (s + i == e) return 1; i = i + 1; } return 0; }
