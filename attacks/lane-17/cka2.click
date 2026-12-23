import click::separation;
verifying "cka2.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
theorem move(n: int32*, d: int32*, slot: int32*) { requires separate(vec(n, d), memory(*slot)); ensures separate(vec(n, d), memory(*slot)); }
int32 f(int32* n, int32* d, int32* slot) {
    owns *n; owns d[0..2];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    step(); 
    apply(move(n, d, slot));
    step(); step(); step();
    close();
}
