verifying "spans.rs";

resource span(h: *mut i32, b: *mut i32) { owns *h; owns b[0..*h]; }

extern fn grow(h: &mut i32, b: &mut i32) {
    consumes *b;
    owns span(h, b);
    ensures *h == 1;
}

fn f(h: &mut i32, b: &mut i32) -> i32 {
    owns span(h, b);
    owns *b;
    requires *h == 0;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop { decreases 1 - i; invariant 0 <= i and i <= 1; }
    step_until(function.exit);
    close();
}
