verifying "src/lib.rs";

fn sample::read(r: &sample::Reading) -> u32 {
    views r.value;
    ensures result == r.value;
}
