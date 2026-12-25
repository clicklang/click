verifying "leak.rs";
resource cell(p: *mut i32) { owns *p; }
fn set(p: &mut i32) -> i32 {
    owns cell(p);
    ensures separate(cell(p), memory(*p));
} by {
    with (cell(p)) { have separate(cell(p), memory(*p)) by close(); step(); }
    step_until(function.exit);
    close();
}
