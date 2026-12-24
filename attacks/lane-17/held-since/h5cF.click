import click::separation;
verifying "h5c.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
extern void put(int32* n, int32* d) { owns vec(n, d); }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
step_until(function.exit); close();
}
