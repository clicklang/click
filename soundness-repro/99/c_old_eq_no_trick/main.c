int main(void) { struct s v = {5,0}; int o = v.x; f(&v); printf("claim: old x == new x; old=%d new=%d\n", o, v.x); return 0; }
