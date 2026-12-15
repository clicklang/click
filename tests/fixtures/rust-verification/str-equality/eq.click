import click::bytes;
verifying "eq.rs";

fn eq::same(a: &str, b: &str) -> bool {
    ensures result implies click::rust::str::equal(a, b);
    ensures not result implies not click::rust::str::equal(a, b);
}

fn eq::different(a: &str, b: &str) -> bool {
    ensures result implies not click::rust::str::equal(a, b);
    ensures not result implies click::rust::str::equal(a, b);
}

fn eq::key(a: &str) -> bool {
    ensures result implies a.len() == 3u64;
}

fn eq::nul() -> bool {
    ensures result;
} by {
    step_until(statement(2).call(str::ne, 0).entry);
    step();
    have not bytes::same_content(left.as_ptr(), 3u64, right.as_ptr(), 3u64) by {
        reveal(bytes::same_content(left.as_ptr(), 3u64, right.as_ptr(), 3u64));
        reveal(bytes::equal(left.as_ptr(), 0u64, right.as_ptr(), 0u64, 3u64));
        if bytes::same_content(left.as_ptr(), 3u64, right.as_ptr(), 3u64) {
            instantiate((0u64..3u64).all(|k| { left.as_ptr()[0u64 + k] == right.as_ptr()[0u64 + k] }), 2u64);
            close();
        } else { close(); }
    }
}

fn eq::repeated() -> bool {
    ensures result;
} by {
    step_until(statement(2).call(str::eq, 0).entry);
    step();
    have bytes::same_content(left.as_ptr(), 2u64, right.as_ptr(), 2u64) by {
        reveal(bytes::same_content(left.as_ptr(), 2u64, right.as_ptr(), 2u64));
        reveal(bytes::equal(left.as_ptr(), 0u64, right.as_ptr(), 0u64, 2u64));
        close();
    }
}
