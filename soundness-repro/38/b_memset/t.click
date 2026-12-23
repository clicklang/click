verifying "t.c";
int32 f(uint8* p, uint64 n) {
    requires p == 0;
    requires n == 0u64;
    ensures result == 1;
}
