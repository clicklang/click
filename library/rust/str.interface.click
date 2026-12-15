// The contracts of the Rust `str` core methods, one `fn` per method: a call
// of `s.len()` on a `&str` in imported Rust is a call of `str::len`. A
// `&str` is a shared slice of the UTF-8 bytes it refers to, so each
// contract states its method over that slice; `as_bytes` gives the same
// slice at the byte slice type (`click::rust::str::as_bytes`). This file is
// not a module: the Rust importer appends to a sidecar the contract of each
// method an import calls, and only those, so each stays on one line.

fn str::len(s: &str) -> usize { ensures result == s.len(); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::is_empty(s: &str) -> bool { ensures result == (s.len() == 0u64); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::as_bytes(s: &str) -> &[u8] { ensures result == click::rust::str::as_bytes(s); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::eq(left: &str, right: &str) -> bool { ensures result implies click::rust::str::equal(left, right); ensures not result implies not click::rust::str::equal(left, right); ensures click::utf8::valid(left.as_ptr(), left.len()); ensures click::utf8::valid(right.as_ptr(), right.len()); }
fn str::ne(left: &str, right: &str) -> bool { ensures result implies not click::rust::str::equal(left, right); ensures not result implies click::rust::str::equal(left, right); ensures click::utf8::valid(left.as_ptr(), left.len()); ensures click::utf8::valid(right.as_ptr(), right.len()); }
fn str::is_char_boundary(s: &str, index: usize) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result implies click::utf8::boundary(s.as_ptr(), s.len(), index); ensures not result implies not click::utf8::boundary(s.as_ptr(), s.len(), index); }
