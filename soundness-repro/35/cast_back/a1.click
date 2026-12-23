import click::integer;
verifying "a1.c";
int32 g(uint32* q, uint64 a) { requires a == address(q + 4611686018427387904u64); ensures result == 0; } by { have q + 4611686018427387904u64 != q; step_until(function.exit); close(); }
int32 f(uint32* q) { ensures result == 0; } by { apply(integer::uint32_pointer_add_address_uint64(q, 4611686018427387904u64)); have address(q + 4611686018427387904u64) == address(q); step_until(function.exit); close(); }
