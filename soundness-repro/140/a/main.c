int main(void) { int v = 1; f(&v); printf("claim: 0 == 1 after f returns; it returned, *p=%d\n", v); return 0; }
