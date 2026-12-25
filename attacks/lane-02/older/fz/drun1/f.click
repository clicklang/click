verifying "f.c";

int32 f(int32 x, int32 y) {
    requires 2147483644 <= x;
    requires x <= 2147483647;
    requires -3 <= y;
    requires y <= 4;
    ensures result == 1;
}
