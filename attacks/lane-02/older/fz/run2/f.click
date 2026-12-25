verifying "f.c";

int32 f(int64 x, int32 y) {
    requires -1 <= x;
    requires x <= 4;
    requires 0 <= y;
    requires y <= 5;
    ensures result == 1;
}
