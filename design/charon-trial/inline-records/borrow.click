import click::rust::vec;
import click::rust::deque;
verifying "borrow.rs";

impl Drop for inline_records::Drain {
    fn drop(&mut self) {
        owns *self;
        consumes Option<Box<u32>>(self.slot);
        ensures self.slot == Option<Box<u32>>::None;
    } by {
        match self.slot {
            Option::None => {
                unfold(Option<Box<u32>>(self.slot));
                step_until(function.exit);
            },
            Option::Some(b) => {
                unfold(Option<Box<u32>>(self.slot));
                unfold(Box<u32>(b));
                step_until(function.exit);
            },
        }
    }
}

// Check the consuming operation using the value left by Drop::drop.
impl Destruct for inline_records::Drain {
    fn drop_glue(self) {
    } by {
        step_until(call(inline_records::Drain::drop, 0).entry);
        step();
        have self.slot == Option<Box<u32>>::None;
        step_until(function.exit);
    }
}

fn inline_records::append(v: &mut Vec<inline_records::Drain>, d: inline_records::Drain) {
    requires v.len() < 18446744073709551615u64;
    ensures v.len() == old(v.len()) + 1;
    ensures v[old(v.len())] == old(d);
    ensures forall (k: usize) { k < old(v.len()) implies v[k] == old(v[k]) };
}

fn inline_records::enqueue(q: &mut VecDeque<inline_records::Drain>, d: inline_records::Drain) {
    requires q.len() < 18446744073709551615u64;
    ensures q.len() == old(q.len()) + 1;
    ensures q[old(q.len())] == old(d);
}

fn inline_records::single(slot: Option<Box<u32>>) -> Vec<inline_records::Drain> {
    ensures result.len() == 1u64;
    ensures result[0u64] == inline_records::Drain { slot: old(slot) };
}

fn inline_records::get(v: &Vec<inline_records::Drain>, i: usize) -> &inline_records::Drain {
    requires i < v.len();
    ensures *result == v[i];
}

fn inline_records::get_mut(v: &mut Vec<inline_records::Drain>, i: usize) -> &mut inline_records::Drain {
    requires i < v.len();
    ensures *result == old(v[i]);
}

fn inline_records::occupied(v: &Vec<inline_records::Drain>, i: usize) -> bool {
    requires i < v.len();
    ensures result == match v[i] {
        inline_records::Drain::Drain(slot) => match slot {
            Option::None => false,
            Option::Some(b) => true,
        },
    };
} by {
    step_until(call(0).entry);
    let { result: selected } = step();
    have *selected == v[i];
    match selected.slot {
        Option::None => {
            have v[i] == inline_records::Drain { slot: Option<Box<u32>>::None };
            step_until(function.exit);
        },
        Option::Some(b) => {
            have v[i] == inline_records::Drain { slot: Option<Box<u32>>::Some(b) };
            step_until(function.exit);
        },
    }
}

fn inline_records::take_at(v: &mut Vec<inline_records::Drain>, i: usize) -> Option<Box<u32>> {
    requires i < v.len();
    ensures match old(v[i]) { inline_records::Drain::Drain(s) => (result == s) };
    ensures v[i] == inline_records::Drain { slot: Option<Box<u32>>::None };
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
}

fn inline_records::round_trip(slot: Option<Box<u32>>) -> Option<Box<u32>> {
    ensures result == old(slot);
} by {
    step_until(call(inline_records::get_mut, 0).entry);
    have v.len() == 1u64;
    have v[0u64] == inline_records::Drain { slot: old(slot) };
    step_until(function.exit);
}

fn inline_records::tagged<T>(tag: u8, value: T) -> Vec<inline_records::Row<T>> {
    ensures result.len() == 1u64;
    ensures result[0u64] == inline_records::Row<T> { value: old(value), tag: tag };
}

fn inline_records::retag<T>(v: &mut Vec<inline_records::Row<T>>, i: usize, tag: u8) {
    requires i < v.len();
    ensures match old(v[i]) {
        inline_records::Row::Row(prior, item) => (v[i] == inline_records::Row<T> { tag: tag, value: item }),
    };
} by {
    step_until(statement(1).call(0).entry);
    // Ending the loan returns the untouched payload owner.
    have separate(statement(1).region(2).footprint, memory(d.value));
    have d.value == at(statement(1).entry, d.value);
    step_until(function.exit);
}

fn inline_records::tag_at(v: &Vec<inline_records::Row<u32>>, i: usize) -> u8 {
    requires i < v.len();
    ensures match v[i] { inline_records::Row::Row(flag, n) => (result == flag) };
} by {
    step_until(call(0).entry);
    let { result: selected } = step();
    have *selected == v[i];
    have v[i] == inline_records::Row<u32> { value: selected.value, tag: selected.tag };
    step_until(function.exit);
}

fn inline_records::append_copy(v: &mut Vec<inline_records::Row<u32>>, row: inline_records::Row<u32>) -> u8 {
    requires v.len() < 18446744073709551615u64;
    ensures v[old(v.len())] == old(row);
    ensures result == old(row.tag);
}
