import click::separation;
verifying "che9.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; fact *n <= 2; }
extern void put(int32* n, int32* d) { owns vec(n, d); }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    step_until(statement(1).entry);
    loop {
        decreases 1 - i;
        invariant 0 <= i;
        invariant i <= 1;
        invariant separate(vec(n, d), memory(*slot));
        owns vec(n, d);
    }
    step_until(function.exit);
    close();
}
