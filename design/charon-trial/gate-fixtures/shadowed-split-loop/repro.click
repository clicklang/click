verifying "borrow.rs";
import click::integer;
fn walk(bytes: &[u8]) -> usize {
    requires bytes.len() <= 2147483647u64;
    ensures true;
} by {
    have bytes.len() % 4u64 <= bytes.len() by close();
    apply(integer::uint64_subtract_to_integer(bytes.len(), bytes.len() % 4u64));
    have to_integer(bytes.len() - bytes.len() % 4u64) <= to_integer(bytes.len()) by close();
    step_until(loop(0).entry);
    have bytes.len() == old(bytes.len()) - old(bytes.len()) % 4u64 by close();
    loop {
        decreases bytes.len() - i;
        invariant i <= bytes.len();
        invariant bytes.len() % 4u64 == 0u64;
    }
}
