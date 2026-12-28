verifying "slot.rs";

fn enum_layouts::store(s: &mut enum_layouts::Slot, n: u32) {
    owns *s;
    ensures sizeof(Option<u32>) == 8u64;
    ensures alignof(Option<u32>) == 4u64;
    ensures offsetof(enum_layouts::Slot, count) == 8u64;
    ensures s.value == Option<u32>::Some(n);
    ensures s.count == old(s.count);
}

fn enum_layouts::store_count(s: &mut enum_layouts::Slot, n: u32) {
    owns *s;
    ensures s.count == n;
    ensures s.value == old(s.value);
}

fn enum_layouts::take(s: &mut enum_layouts::Slot) -> Option<u32> {
    owns *s;
    ensures result == old(s.value);
    ensures s.value == Option<u32>::None;
    ensures s.count == old(s.count);
}

fn enum_layouts::read(s: &enum_layouts::Slot) -> Option<u32> {
    views *s;
    ensures result == old(s.value);
}

// The field starts at a valid address for alignment 4, at offset 4.
fn enum_layouts::write(f: &mut enum_layouts::Frame, n: u32) {
    owns *f;
    ensures sizeof(enum_layouts::Mark<u32>) == 8u64;
    ensures alignof(enum_layouts::Mark<u32>) == 4u64;
    ensures offsetof(enum_layouts::Frame, mark) == 4u64;
    ensures offsetof(enum_layouts::Frame, after) == 12u64;
    ensures f.mark == enum_layouts::Mark<u32>::Value(n);
    ensures f.before == old(f.before);
    ensures f.after == old(f.after);
}

fn enum_layouts::tiny(p: &mut enum_layouts::Tiny, n: u8) {
    owns *p;
    ensures sizeof(enum_layouts::Mark<u8>) == 2u64;
    ensures alignof(enum_layouts::Mark<u8>) == 1u64;
    ensures offsetof(enum_layouts::Tiny, mark) == 1u64;
    ensures offsetof(enum_layouts::Tiny, right) == 3u64;
    ensures p.mark == enum_layouts::Mark<u8>::Value(n);
    ensures p.left == old(p.left);
    ensures p.right == old(p.right);
}
