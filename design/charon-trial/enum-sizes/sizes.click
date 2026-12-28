verifying "sizes.rs";
// A crate enum takes the bytes its declaration gives it: `Level` one,
// `Wide` 16.

fn set(held: &mut Held, value: Wide) {
    owns *held;
    ensures held.value == value;
    ensures (held as (uint64 *))[2] == old((held as (uint64 *))[2]);
}

theorem apart(p: uint8*, q: uint8*) {
    requires separate(memory(p[0..1]), memory(q[0..1]));
    ensures p != q by { close(); }
}

fn one(level: &mut Level, next: &mut u8) -> i32 {
    owns *level;
    owns *next;
    ensures result == 1;
    ensures next != (level as (uint8 *)) + 0;
} by {
    have separate(memory(next[0..1]), memory(((level as (uint8 *)) + 0)[0..1])) by { close(); }
    apply(apart(next, (level as (uint8 *)) + 0));
    step_until(function.exit);
    close();
}

fn kept(level: &mut Level, other: &mut Level, value: Level) {
    owns *level;
    owns *other;
    ensures *level == value;
    ensures *other == old(*other);
}

// `Large` takes 72 bytes.
fn replace(around: &mut Around, value: Large) {
    owns *around;
    ensures around.value == value;
    ensures around.count == old(around.count);
}
