// The contracts of the Rust `str` core methods, one `fn` per method: a call
// of `s.len()` on a `&str` in imported Rust is a call of `str::len`. A
// `&str` is a shared slice of the UTF-8 bytes it refers to, so each
// contract states its method over that slice; `as_bytes` gives the same
// slice at the byte slice type (`click::rust::str::as_bytes`). This file is
// not a module: the Rust importer appends to a sidecar the contract of each
// method an import calls, and only those, so each stays on one line.

fn str::len(s: &str) -> usize { ensures result == s.len(); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::is_ascii(s: &str) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result implies click::utf8::ascii(s.as_ptr(), s.len()); ensures not result implies not click::utf8::ascii(s.as_ptr(), s.len()); }
fn str::is_empty(s: &str) -> bool { ensures result == (s.len() == 0u64); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::as_bytes(s: &str) -> &[u8] { ensures result == click::rust::str::as_bytes(s); ensures click::utf8::valid(s.as_ptr(), s.len()); }
fn str::eq(left: &str, right: &str) -> bool { ensures result implies click::rust::str::equal(left, right); ensures not result implies not click::rust::str::equal(left, right); ensures click::utf8::valid(left.as_ptr(), left.len()); ensures click::utf8::valid(right.as_ptr(), right.len()); }
fn str::ne(left: &str, right: &str) -> bool { ensures result implies not click::rust::str::equal(left, right); ensures not result implies click::rust::str::equal(left, right); ensures click::utf8::valid(left.as_ptr(), left.len()); ensures click::utf8::valid(right.as_ptr(), right.len()); }
fn str::is_char_boundary(s: &str, index: usize) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result implies click::utf8::boundary(s.as_ptr(), s.len(), index); ensures not result implies not click::utf8::boundary(s.as_ptr(), s.len(), index); }
fn str::split_at(s: &str, mid: usize) -> (&str, &str) { requires click::utf8::boundary(s.as_ptr(), s.len(), mid); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == (click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, mid)), click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), mid, s.len()))); }
fn str::index(s: &str, start: usize, end: usize) -> &str { requires start <= end; requires click::utf8::boundary(s.as_ptr(), s.len(), start); requires click::utf8::boundary(s.as_ptr(), s.len(), end); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), start, end)); }
fn str::index_from(s: &str, start: usize) -> &str { requires click::utf8::boundary(s.as_ptr(), s.len(), start); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), start, s.len())); }
fn str::index_to(s: &str, end: usize) -> &str { requires click::utf8::boundary(s.as_ptr(), s.len(), end); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, end)); }
fn str::index_full(s: &str) -> &str { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == s; }
fn str::index_inclusive(s: &str, start: usize, end: usize) -> &str { requires end < s.len(); requires start <= end + 1u64; requires click::utf8::boundary(s.as_ptr(), s.len(), start); requires click::utf8::boundary(s.as_ptr(), s.len(), end + 1u64); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), start, end + 1u64)); }
fn str::index_to_inclusive(s: &str, end: usize) -> &str { requires end < s.len(); requires click::utf8::boundary(s.as_ptr(), s.len(), end + 1u64); ensures click::utf8::valid(s.as_ptr(), s.len()); ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, end + 1u64)); }
fn str::trim_ascii(s: &str) -> &str { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures click::utf8::valid(result.as_ptr(), result.len()); ensures result.len() <= s.len(); ensures click::rust::str::trimmed_ascii(s, result); }
fn str::starts_with(s: &str, pattern: &str) -> bool { ensures click::utf8::valid(s.as_ptr(), s.len()); ensures click::utf8::valid(pattern.as_ptr(), pattern.len()); ensures result implies click::rust::str::starts_with(s, pattern); ensures not result implies not click::rust::str::starts_with(s, pattern); }
