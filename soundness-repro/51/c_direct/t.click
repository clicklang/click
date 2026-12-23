theorem direct(p: uint8*, k: uint64) {
    requires p != 0;
    requires p + k != 0;
    ensures defined((p + k) - p) by { have same_allocation(p, p + k) by { close(); } close(); }
}
