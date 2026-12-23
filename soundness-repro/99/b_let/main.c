int main(void) { int v = 0; f(&v); printf("claim: 0 == 1 after f returns; f returned, *p=%d\n", v); return 0; }
