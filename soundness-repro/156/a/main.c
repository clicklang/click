int main(void) { unsigned char c = 7; w(&c); printf("claim: 0 == 1 after w returns; it returned, *p=%d\n", c); return 0; }
