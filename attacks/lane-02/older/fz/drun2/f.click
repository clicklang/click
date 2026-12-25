verifying "f.c";

int32 f(uint8 x) {
    requires 0 <= x;
    requires x <= 100;
    ensures result == 1;
}
