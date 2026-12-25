verifying "f.c";

int32 f(uint32 x) {
    requires 120 <= x;
    requires x <= 380;
    ensures result == 1;
}
