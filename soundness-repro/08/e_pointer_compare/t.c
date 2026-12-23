int32 f() {
    int32 a[2]; int32 b[2]; a[0] = 1; b[0] = 1;
    if ((a + 2) == (b + 0)) { return 7; }
    return 0;
}
