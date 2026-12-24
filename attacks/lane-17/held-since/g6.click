import click::separation;
verifying "g6.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; fact 0 <= *n; fact *n <= 2; }
int32 f(int32* n, int32* d, int32* slot, int32* r) {
    owns vec(n, d); owns *r;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    step_until(statement(1).entry);
    loop {
        invariant 0 <= i;
        invariant i <= 1;
        decreases 1 - i;
        invariant separate(vec(n, d), memory(*slot));
        owns *r;
    }
    step_until(function.exit);
    close();
}
