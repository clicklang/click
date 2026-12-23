int main(void) { struct P a, b; memset(&a, 0, sizeof a); memset(&b, 2, sizeof b); printf("claim: 1; got %d\n", caller(&a, &b)); return 0; }
