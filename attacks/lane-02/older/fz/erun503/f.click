verifying "f.c";

int32 f(int32 x, int32 y) {
    requires 1 <= x;
    requires x <= 8;
    requires 1 <= y;
    requires y <= 4;
    ensures result == 1;
}
