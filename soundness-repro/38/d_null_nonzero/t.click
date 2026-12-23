verifying "t.c";
int32 f(uint8* p, const uint8* q, uint64 n) {
    requires p == 0;
    requires n == 1u64;
    ensures result == 1;
}
