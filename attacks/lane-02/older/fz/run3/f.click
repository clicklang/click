verifying "f.c";

int32 f(int64 x) {
    requires x <= 2147483648;
    ensures result == 1;
}
