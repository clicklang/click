authorized resource ref(c: int32*) {}
verifying "t.c";
void add(int32* c) {
    owns c[0..1];
    owns authority(ref(c));
    requires c[0] == 0;
    requires count(ref(c)) == 0;
    ensures c[0] == 0;
    ensures count(ref(c)) == 0;
} by {
    step(); step();
    have c[0] == count(ref(c));
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant c[0] == count(ref(c));
        maintain by { step(); create(ref(c)); step(); close(); }
    }
    have c[0] == count(ref(c)); have count(ref(c)) == 0;
    step_until(function.exit);
    close();
}
int32 life() { ensures result == 0; } by {
    step(); step();
    create(authority(ref(&x)));
    step();
    destroy(authority(ref(&x)));
    step_until(function.exit);
    close();
}
