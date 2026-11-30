verifying "methods.rs";

fn call_slice_methods::whole(bytes: &[u8]) -> &[u8] {
    ensures result.len() == bytes.len();
    ensures result.as_ptr() == bytes.as_ptr();
}

// `whole(bytes).len()` reads the length of the slice the call returned.
fn call_slice_methods::whole_len(bytes: &[u8]) -> usize {
    ensures result == bytes.len();
}

// `s.as_bytes().len()` reads the length of the library call's byte view.
fn call_slice_methods::byte_count(s: &str) -> usize {
    ensures result == s.len();
}
