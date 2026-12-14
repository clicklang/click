verifying "literals.rs";

fn literals::text() -> &str {
    ensures result.len() == 5u64;
    ensures click::rust::str::as_bytes(result)[3] == 0u8;
    ensures click::rust::str::as_bytes(result)[4] == 33u8;
}

fn literals::empty() -> &str {
    ensures result.len() == 0u64;
}

fn literals::size() -> usize {
    ensures result == 5u64;
}

fn literals::byte() -> u8 {
    ensures result == 169u8;
}
