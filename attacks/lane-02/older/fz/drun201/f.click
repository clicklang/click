verifying "f.c";

int32 f(int32 x, int32 y) {
    requires 0 <= x;
    requires x <= 7;
    requires -4 <= y;
    requires y <= 3;
    ensures result == 1;
}
