verifying "f.c";

int32 f(uint64 x) {
    requires x <= 100;
    ensures result == 1;
}
