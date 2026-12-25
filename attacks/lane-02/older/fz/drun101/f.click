verifying "f.c";

int32 f(int32 x) {
    requires 0 <= x;
    requires x <= 8;
    ensures result == 1;
}
