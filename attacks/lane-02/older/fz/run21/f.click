verifying "f.c";

int32 f(int32 x) {
    requires 1 <= x;
    requires x <= 4;
    ensures result == 1;
}
