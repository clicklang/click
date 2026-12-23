verifying "t.cpp";
uint64 bytes(int32* p, uint64 n) { ensures n <= 4611686018427387903u64; }
int32 probe(int32* p, uint64 n) { ensures result == 1; } by {
    step(); step();
    have n <= 4611686018427387903u64 by { close(); }
    step_until(function.exit);
    close();
}
