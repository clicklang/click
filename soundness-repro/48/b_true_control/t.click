verifying "t.cpp";
uint64 bytes(int32* p, uint64 n) { requires n <= 4611686018427387903u64; ensures result == n * 4u64; }
int32 probe(int32* p, uint64 n) { requires n <= 4611686018427387903u64; ensures result == 1; }
