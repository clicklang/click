import click::separation;
verifying "cka1.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot, int32 c) {
    owns *n; owns d[0..2];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    branch { true => { step(); have separate(at(function.entry, vec(n, d)), memory(*slot)) by close(); } false => { step(); } }
    step_until(function.exit);
    close();
}
