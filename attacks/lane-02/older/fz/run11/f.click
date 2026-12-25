verifying "f.c";

int32 f(int16 x) {
    requires -130 <= x;
    requires x <= 0;
    ensures result == 1;
}
