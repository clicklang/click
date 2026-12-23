int main(void) { struct cell c = {0}; printf("claim: returns 0 or 1 (defined)\n"); fflush(stdout); printf("got %d\n", run(&c)); return 0; }
