int run(unsigned long *p) { return 7; }
int main(void) { unsigned long x = 0; return run(&x); }
