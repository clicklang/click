theorem wrong() {
    ensures (0u32..4294967295u32).all(|k| { to_integer(k) <= 2147483647 });
}
