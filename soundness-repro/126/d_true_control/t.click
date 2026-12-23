theorem same_entry(p: int32*, j: int32) {
    requires forall (i: int32) { p[i] == 0 };
    ensures p[j] == 0 by { instantiate(forall (i: int32) { p[i] == 0 }, j); close(); }
}
