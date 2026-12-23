int main(void) { struct s v = {1, 0}; int o = v.x; f(&v); printf("claim: x kept; old=%d new=%d\n", o, v.x); return 0; }
