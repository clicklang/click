verifying "f.c";

int32 f(int32 x) {
    requires -3 <= x;
    requires x <= 17;
    ensures result == 1;
}
