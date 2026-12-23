authorized resource ref(c: int32*) {}
verifying "t.c";
void add(int32* c) {
    owns c[0..1];
    owns authority(ref(c));
    requires c[0] == 0;
    requires count(ref(c)) == 0;
    ensures c[0] == 3;
    ensures count(ref(c)) == 0;
} by {
    step(); step();
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant c[0] == i;
        invariant count(ref(c)) == 0;
        maintain by { step(); create(ref(c)); destroy(ref(c)); step(); close(); }
    }
    step_until(function.exit);
    close();
}
