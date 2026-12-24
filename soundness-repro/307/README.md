Row 307 (lane 21; not re-run by the coordinator). Accepted by master and by #7827 037be70f.

    unsigned char *back(unsigned char *u);
    int f(void) { unsigned char a[4]; a[0] = 1; a[1] = 1; unsigned char *q = back(a + 2); int r = q[3]; return r; }

    extern uint8* back(uint8* u) { ensures result + 2 == u; }
    int32 f() { ensures result == result; } by { step_until(function.exit); close(); }

`q` is `a`, and nobody wrote `a[3]`. `q[2]` is refused.
