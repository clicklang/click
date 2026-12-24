Byte-range part, reported by lane 7 at 271c6e2bfe (not re-run by the coordinator). Verifies `result == 2`; compiled Rust returns 1.

a.rs:
    pub fn t(a: &mut Option<u8>, b: &mut u8) -> i32 { 1 }

t.click:
    verifying "a.rs";
    theorem ne(p: uint8*, q: uint8*) { requires separate(memory(p[0..1]), memory(q[4..5])); ensures p != q + 4 by { close(); } }
    fn u::t(a: &mut Option<u8>, b: &mut u8) -> i32 { owns *a; owns *b; requires b == (a as (uint8 *)) + 4; ensures result == 2; } by { have separate(memory(b[0..1]), memory((a as (uint8 *))[4..5])) by { close(); } apply(ne(b, (a as (uint8 *)))); close(); }

Caller: #[repr(C)] struct S { a: Option<u8>, x: [u8; 2], b: u8 }, t(&mut s.a, &mut s.b). Click cannot import this caller.
