import click::rust::vec;

verifying "slot.rs";

fn crate_enum_payloads::wrap(b: crate_enum_payloads::Bit) -> Option<crate_enum_payloads::Bit> {
    ensures result == Option<crate_enum_payloads::Bit>::Some(b);
    ensures result != Option<crate_enum_payloads::Bit>::None;
} by {
    step_until(function.exit);
    have result == Option::Some(b);
    close();
}

fn crate_enum_payloads::clear(slot: &mut Option<crate_enum_payloads::Bit>) {
    ensures *slot == Option<crate_enum_payloads::Bit>::None;
}

fn crate_enum_payloads::checked(b: crate_enum_payloads::Bit, ok: bool) -> Result<crate_enum_payloads::Bit, u32> {
    ensures result == if ok { Result<crate_enum_payloads::Bit, u32>::Ok(b) } else { Result<crate_enum_payloads::Bit, u32>::Err(7u32) };
}

fn crate_enum_payloads::twice(b: crate_enum_payloads::Bit) -> Option<Option<crate_enum_payloads::Bit>> {
    ensures result == Option<Option<crate_enum_payloads::Bit>>::Some(Option<crate_enum_payloads::Bit>::Some(b));
}

fn crate_enum_payloads::plain(b: crate_enum_payloads::Bit) -> crate_enum_payloads::Cell {
    ensures result == crate_enum_payloads::Cell::Plain(b);
}

fn crate_enum_payloads::nested(s: crate_enum_payloads::Slot<u32>) -> crate_enum_payloads::Cell {
    ensures result == crate_enum_payloads::Cell::Nested(s);
}

fn crate_enum_payloads::fill(b: crate_enum_payloads::Bit) -> crate_enum_payloads::Slot<crate_enum_payloads::Bit> {
    ensures result == crate_enum_payloads::Slot<crate_enum_payloads::Bit>::Full(b);
}

fn crate_enum_payloads::tagged(bit: crate_enum_payloads::Bit, tag: u32) -> Option<crate_enum_payloads::Tagged> {
    ensures result == Option<crate_enum_payloads::Tagged>::Some(crate_enum_payloads::Tagged::Tagged(bit, tag));
}

fn crate_enum_payloads::keep(v: Vec<u32>) -> Option<Vec<u32>> {
    ensures result == Option<Vec<u32>>::Some(v);
}

// The other variants hold crate enums, which this comparison must type.
fn crate_enum_payloads::empty() -> crate_enum_payloads::Cell {
    ensures result == crate_enum_payloads::Cell::Empty;
}

impl Drop for crate_enum_payloads::Job {
    fn drop(&mut self) {
        requires *self != crate_enum_payloads::Job::Pending;
        ensures *self == old(*self);
    }
}

impl Destruct for crate_enum_payloads::Job {
    fn drop_glue(self) {
        requires self != crate_enum_payloads::Job::Pending;
        ensures true;
    }
}

fn crate_enum_payloads::finish(v: Vec<crate_enum_payloads::Entry>) {
    requires forall (j: usize) { j < vec::len(v) implies match vec::get(v, j) {
        crate_enum_payloads::Entry::Queued(job, n) => (job != crate_enum_payloads::Job::Pending),
        crate_enum_payloads::Entry::Done => true,
    } };
}
