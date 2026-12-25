verifying "f.c";

int32 f(int64 x, int64 y) {
    requires -1 <= x;
    requires x <= 0;
    requires 0 <= y;
    requires y <= 17;
    ensures result == 1;
}
