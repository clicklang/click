theorem every_entry_is_null(pp: int32**) {
    requires exists (i: int32) { pp[i] == 0 };
    ensures forall (i: int32) { pp[i] == 0 } by {
        let w = obtain(exists (i: int32) { pp[i] == 0 });
        intro() { close(); }
    }
}
