import click::separation;
verifying "h1c.c";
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
step(); have *n == 1 by close(); unfold(vec(n, d)); fold(vec(n, d)); unfold(vec(n, d)); step(); fold(vec(n, d)); unfold(vec(n, d)); fold(vec(n, d)); step(); step(); close();
}
