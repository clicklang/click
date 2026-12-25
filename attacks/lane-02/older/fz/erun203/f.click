verifying "f.c";

int32 f(int16 x, uint32 y) {
    requires 0 <= x;
    requires x <= 3;
    requires 0 <= y;
    requires y <= 12;
    ensures result == 1;
}
