verifying "x.rs";
fn x::g<T>(x: T, y: &mut u32) -> T {
    ensures forall (v: T) { v == old(v) };
}
fn x::f() -> u32 {
    ensures result == 5u32;
} by {
    step_until(statement(1).call(1).entry);
    fold(Box<u32>(statement(1).call(0).result));
    step();
    instantiate(forall (v: Box<u32>) { v == at(statement(1).call(1).entry, v) }, b);
    unfold(Box<u32>(statement(1).call(1).result));
    step_until(function.exit);
    close();
}
