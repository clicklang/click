verifying "t.c";
int32* back(int32* p, uint32 i) { requires i == 1u32; owns p[-1..1]; ensures result == p - i; }
