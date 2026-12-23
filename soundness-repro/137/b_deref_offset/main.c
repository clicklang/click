int main(void) { int v = 1; f(&v); printf("claim: kept; old=1 new=%d\n", v); return 0; }
