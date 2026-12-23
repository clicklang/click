int32 f() {
    uint64 a = 0; uint64 b = 1;
    { int32 x = 1; int32* p = &x; a = (uint64) p; }
    { int32 y = 1; int32* q = &y; b = (uint64) q; }
    if (a == b) { return 7; }
    return 0;
}
