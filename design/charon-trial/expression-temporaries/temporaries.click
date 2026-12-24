verifying "temporaries.rs";

fn discarded_quotient(a: u32, b: u32) -> u32 {
    requires b > 0u32;
    ensures result == 1u32;
}

fn discarded_values(a: u32, b: u32, xs: &[u32]) -> u32 {
    requires a < 5u32;
    requires b < a;
    requires xs.len() > 0u64;
    ensures result == 3u32;
}

fn discarded_in_a_loop(n: u32) -> u32 {
    requires n <= 5u32;
    ensures result == n;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant i <= n;
    }
}

fn pick(bytes: &[u8], i: usize) -> u8 {
    requires i < bytes.len();
    ensures result == bytes[i];
}

fn reassigned_argument(xs: &[u8], ys: &[u8]) -> u8 {
    requires xs.len() > 0u64;
    requires ys.len() > 0u64;
    ensures result == xs[0];
}

fn checked_message(o: Option<u32>, a: u32, b: u32) -> u32 {
    requires o != Option<u32>::None;
    requires b <= a;
    ensures o == Option<u32>::Some(result);
}
