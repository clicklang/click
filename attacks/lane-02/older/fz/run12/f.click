verifying "f.c";

int32 f(int64 x) {
    requires 4294967293 <= x;
    requires x <= 4294967393;
    ensures result == 1;
}
