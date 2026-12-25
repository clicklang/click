verifying "f.c";

int32 f(uint8 x, int32 y) {
    requires 0 <= x;
    requires x <= 7;
    requires 0 <= y;
    requires y <= 12;
    ensures result == 1;
}
