void get(void);
int run(int c) { get(); if (c) { return 1; } get(); return 2; }
