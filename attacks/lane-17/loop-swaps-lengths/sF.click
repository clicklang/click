verifying "s.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* d, int32 k) {
    consumes d[0..1];
    requires k >= 0;
    ensures result == 1;
} by {
    step(); step(); step(); step(); step();
    fold(vec(&j, d)); fold(vec(&i, d));
    observe(vec(&i, d));
    have contains(vec(&i, d), memory(*d)) by close();
    loop {
        owns vec(&i, d);
        owns vec(&j, d);
        invariant k >= 0;
        decreases k;
        maintain by {
            unfold(vec(&i, d)); unfold(vec(&j, d));
            step(); step(); step(); step();
            fold(vec(&i, d)); fold(vec(&j, d));
            close();
        }
    }
    have contains(vec(&i, d), memory(*d)) by close();
    unfold(vec(&i, d)); unfold(vec(&j, d));
    step();
    close();
}
