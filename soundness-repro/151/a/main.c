int main(void) { int v = 0; caller(&v); printf("claim: 0 == 1 after caller returns; it returned, *p=%d\n", v); return 0; }
