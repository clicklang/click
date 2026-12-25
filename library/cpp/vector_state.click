// Logical state of an existing std::vector<unsigned char>. The state owns the
// vector object's 24 bytes, so overwriting the object gives the state up.
abstract resource vector_state(vector: const void*) {
    field length: uint64;
    field data: uint8*;
    owns (vector as (uint8*))[0..24];
}
