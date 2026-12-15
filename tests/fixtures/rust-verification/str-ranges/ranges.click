import click::utf8;
verifying "ranges.rs";

fn ranges::split(s: &str, n: usize) -> (&str, &str) {
    requires utf8::boundary(s.as_ptr(), s.len(), n);
    ensures result == (click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, n)), click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), n, s.len())));
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), n));
    reveal(utf8::continuation(s.as_ptr()[n]));
}

fn ranges::parts(s: &str, n: usize) -> usize {
    requires utf8::boundary(s.as_ptr(), s.len(), n);
    ensures result == s.len();
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), n));
    reveal(utf8::continuation(s.as_ptr()[n]));
}

fn ranges::middle(s: &str, i: usize, j: usize) -> &str {
    requires i <= j;
    requires utf8::boundary(s.as_ptr(), s.len(), i);
    requires utf8::boundary(s.as_ptr(), s.len(), j);
    ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), i, j));
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), i));
    reveal(utf8::continuation(s.as_ptr()[i]));
    reveal(utf8::boundary(s.as_ptr(), s.len(), j));
    reveal(utf8::continuation(s.as_ptr()[j]));
}

fn ranges::left(s: &str, i: usize) -> &str {
    requires utf8::boundary(s.as_ptr(), s.len(), i);
    ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, i));
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), i));
    reveal(utf8::continuation(s.as_ptr()[i]));
}

fn ranges::right(s: &str, i: usize) -> &str {
    requires utf8::boundary(s.as_ptr(), s.len(), i);
    ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), i, s.len()));
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), i));
    reveal(utf8::continuation(s.as_ptr()[i]));
}

fn ranges::full(s: &str) -> &str {
    ensures result == s;
}

fn ranges::inclusive(s: &str, i: usize, j: usize) -> &str {
    requires j < s.len();
    requires i <= j + 1u64;
    requires utf8::boundary(s.as_ptr(), s.len(), i);
    requires utf8::boundary(s.as_ptr(), s.len(), j + 1u64);
    ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), i, j + 1u64));
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), i));
    reveal(utf8::continuation(s.as_ptr()[i]));
    reveal(utf8::boundary(s.as_ptr(), s.len(), j + 1u64));
    reveal(utf8::continuation(s.as_ptr()[j + 1u64]));
}

fn ranges::through(s: &str, i: usize) -> &str {
    requires i < s.len();
    requires utf8::boundary(s.as_ptr(), s.len(), i + 1u64);
    ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), 0u64, i + 1u64));
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), i + 1u64));
    reveal(utf8::continuation(s.as_ptr()[i + 1u64]));
}

fn ranges::guarded(s: &str, i: usize) -> &str {
    ensures result.len() <= s.len();
}

fn ranges::after(s: &str, offset: usize) -> &str {
    requires offset < s.len();
    requires utf8::boundary(s.as_ptr(), s.len(), offset + 1u64);
    ensures result == click::rust::str::from_utf8_unchecked(click::rust::slice::subslice(click::rust::str::as_bytes(s), offset + 1u64, s.len()));
} by {
    reveal(utf8::boundary(s.as_ptr(), s.len(), offset + 1u64));
    reveal(utf8::continuation(s.as_ptr()[offset + 1u64]));
}
