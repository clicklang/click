verifying "f.c";

int32 f(uint8 x, uint64 y) {
    requires 0 <= x;
    requires x <= 17;
    requires 1 <= y;
    requires y <= 18;
    ensures result == 1;
}
