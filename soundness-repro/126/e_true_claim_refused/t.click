theorem same_entry(pp: int32**, j: int32) {
    requires forall (i: int32) { pp[i] == 0 };
    ensures pp[j] == 0 by { instantiate(forall (i: int32) { pp[i] == 0 }, j); close(); }
}
