verifying "f.c";
int32 g(int32 x) {
    requires 0 <= x;
    requires x <= 100;
    ensures result == 1;
}
