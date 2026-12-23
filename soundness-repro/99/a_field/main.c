int main(void) { struct s v = {0,0}; f(&v); printf("claim: 0 == 1 after f returns; f returned, x=%d\n", v.x); return 0; }
