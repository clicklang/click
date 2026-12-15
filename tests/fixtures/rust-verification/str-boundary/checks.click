import click::utf8;
verifying "checks.rs";

fn checks::boundary(s: &str, index: usize) -> bool {
    ensures utf8::valid(s.as_ptr(), s.len());
    ensures result implies utf8::boundary(s.as_ptr(), s.len(), index);
    ensures not result implies not utf8::boundary(s.as_ptr(), s.len(), index);
}

fn checks::byte_view(s: &str) -> &[u8] {
    ensures result == click::rust::str::as_bytes(s);
    ensures utf8::valid(s.as_ptr(), s.len());
}

fn checks::interior() -> bool {
    ensures not result;
} by {
    step_until(statement(1).call(str::is_char_boundary, 0).entry);
    step();
    have not utf8::boundary(s.as_ptr(), 2u64, 1u64) by {
        reveal(utf8::boundary(s.as_ptr(), 2u64, 1u64));
        reveal(utf8::continuation(s.as_ptr()[1u64]));
        have utf8::continuation(s.as_ptr()[1u64]) by { close(); }
        if utf8::boundary(s.as_ptr(), 2u64, 1u64) { close(); } else { close(); }
    }
}

fn checks::end() -> bool {
    ensures result;
} by {
    step_until(statement(1).call(str::is_char_boundary, 0).entry);
    step();
    have utf8::boundary(s.as_ptr(), 2u64, 2u64) by {
        reveal(utf8::boundary(s.as_ptr(), 2u64, 2u64));
        close();
    }
}

fn checks::past() -> bool {
    ensures not result;
} by {
    step_until(statement(1).call(str::is_char_boundary, 0).entry);
    step();
    have not utf8::boundary(s.as_ptr(), 2u64, 3u64) by {
        reveal(utf8::boundary(s.as_ptr(), 2u64, 3u64));
        if utf8::boundary(s.as_ptr(), 2u64, 3u64) { close(); } else { close(); }
    }
}
