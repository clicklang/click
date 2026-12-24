import click::separation;
verifying "h4.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot, int32* r, int32 c) {
    owns vec(n, d); owns *r;
    consumes d[1..2];
    requires *n == 1;
    requires separate(memory(*n), memory(*r));
    requires separate(vec(n, d), memory(*r));
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
step_until(statement(1).entry); loop { invariant 0 <= i; invariant i <= 1; decreases 1 - i; owns vec(n, d); owns d[1..2]; } step_until(function.exit); close();
}
