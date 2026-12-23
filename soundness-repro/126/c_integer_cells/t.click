theorem every_entry_is_zero(p: int32*) {
    requires exists (i: int32) { p[i] == 0 };
    ensures forall (i: int32) { p[i] == 0 } by {
        let w = obtain(exists (i: int32) { p[i] == 0 });
        intro() { close(); }
    }
}
