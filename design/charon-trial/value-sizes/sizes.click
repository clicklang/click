verifying "sizes.rs";
// A library value held in memory takes the bytes rustc gives it. An
// `Option<u64>` is 16 bytes and a `Vec<u8>` is 24, so a store to the field
// keeps the words after them.

fn value_sizes::set(held: &mut value_sizes::Held, value: Option<u64>) {
    owns *held;
    ensures held.value == value;
    ensures held.count == old(held.count);
    ensures (held as (uint64 *))[2] == old((held as (uint64 *))[2]);
}

fn value_sizes::push(buffer: &mut value_sizes::Buffer, byte: u8) {
    owns *buffer;
    consumes Vec<u8>(buffer.bytes);
    produces Vec<u8>(buffer.bytes);
    requires click::rust::vec::len(buffer.bytes) < 100u64;
    ensures click::rust::vec::len(buffer.bytes)
        == old(click::rust::vec::len(buffer.bytes)) + 1u64;
    ensures buffer.count == old(buffer.count);
    ensures (buffer as (uint64 *))[3] == old((buffer as (uint64 *))[3]);
}

theorem apart(p: uint8*, q: uint8*) {
    requires separate(memory(p[0..1]), memory(q[0..1]));
    ensures p != q by { close(); }
}

fn value_sizes::store(narrow: &mut Option<u8>, other: &mut u8, value: Option<u8>) {
    owns *narrow;
    owns *other;
    ensures *narrow == value;
    ensures *other == old(*other);
    ensures other != (narrow as (uint8 *)) + 1;
} by {
    have separate(memory(other[0..1]), memory(((narrow as (uint8 *)) + 1)[0..1])) by { close(); }
    apply(apart(other, (narrow as (uint8 *)) + 1));
    step_until(function.exit);
    close();
}

fn value_sizes::store_one(count: &mut u32) {
    owns *count;
    ensures *count == 1u32;
}

fn value_sizes::pair(x: (u64, u32), count: &mut u32) -> u64 {
    owns *count;
    ensures result == x.0;
}

fn value_sizes::grow(tail: &mut value_sizes::Tail, byte: u8) {
    owns tail.bytes;
    consumes Vec<u8>(tail.bytes);
    produces Vec<u8>(tail.bytes);
    views tail.count;
    requires click::rust::vec::len(tail.bytes) < 100u64;
    ensures tail.count == old(tail.count);
}

fn value_sizes::mark(tail: &mut value_sizes::Tail) {
    owns tail.count;
    ensures tail.count == 7u64;
}

// A field of a generic struct's instance does too.
fn value_sizes::fill(slot: &mut value_sizes::Slot<u64>, x: u64) {
    owns *slot;
    ensures slot.value == Option<u64>::Some(x);
    ensures slot.count == old(slot.count);
}
