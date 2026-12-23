theorem direct(p: uint8*, k: uint64) {
    requires p != 0;
    requires p + k != 0;
    requires k <= 9223372036854775807u64;
    ensures defined((p + k) - p) by { have same_allocation(p, p + k) by { close(); } close(); }
}
