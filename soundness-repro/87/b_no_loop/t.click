authorized resource ref(c: int32*) {}
verifying "t.c";
void add(int32* c) {
    owns c[0..1];
    owns authority(ref(c));
    requires c[0] == 0;
    requires count(ref(c)) == 0;
    ensures count(ref(c)) == 0;
} by { step(); create(ref(c)); step_until(function.exit); close(); }
