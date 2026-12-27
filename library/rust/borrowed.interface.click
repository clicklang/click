// A slice reborrow keeps the original owner suspended across iterator moves.
abstract resource range_read<T>();
abstract resource range_write<T>();

resource range_hold<T>(v: *const Vec<T>) { views range_read<T>(); }

fn Vec::deref<T>(v: &Vec<T>) -> SliceRef<T> {
    views *v;
    views Vec<T>(*v) as backing;
    projects range_hold<T>(v) from backing;
    ensures click::rust::vec::read_elements(result) == old(*v);
}

fn Vec::deref::on_expiry<T>(v: &Vec<T>) {
    views *v;
    consumes range_hold<T>(v);
}

fn Vec::deref_mut<T>(v: &mut Vec<T>) -> SliceMut<T> {
    owns *v;
    consumes Vec<T>(*v);
    produces range_write<T>();
    ensures *v == old(*v);
    ensures click::rust::vec::write_elements(result) == old(*v);
}

fn Vec::deref_mut::on_expiry<T>(v: &mut Vec<T>, before: Vec<T>) {
    owns *v;
    consumes range_write<T>();
    produces Vec<T>(*v);
    ensures *v == old(*v);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
}

fn Iter::into_iter<T>(it: Iter<T>) -> Iter<T> {
    ensures result == it;
}

fn IterMut::into_iter<T>(it: IterMut<T>) -> IterMut<T> {
    ensures result == it;
}

fn slice::iter<T>(s: SliceRef<T>) -> Iter<T> {
    views range_read<T>();
    ensures click::rust::vec::source(result) == click::rust::vec::read_elements(s);
    ensures click::rust::vec::position(result) == 0u64;
    ensures click::rust::vec::remaining(result) == click::rust::vec::len(click::rust::vec::read_elements(s));
}

fn slice::iter_mut<T>(s: SliceMut<T>) -> IterMut<T> {
    owns range_write<T>();
    ensures click::rust::vec::source_mut(result) == click::rust::vec::write_elements(s);
    ensures click::rust::vec::position_mut(result) == 0u64;
    ensures click::rust::vec::remaining_mut(result) == click::rust::vec::len(click::rust::vec::write_elements(s));
}

resource read_slot<T>(p: *const T) { owns *p; owns T(*p); }

resource read_contents<T>(value: Option<&T>) {
    match value {
        Option::None => {},
        Option::Some(p) => { owns read_slot<T>(p); },
    }
}

// Each result holds a projection of the range until its own expiry.
// Only Some exposes an element through that projection.
resource read_item<T>(value: Option<&T>) { views read_contents<T>(value); }

fn Iter::next<T>(it: &mut Iter<T>) -> Option<&T> {
    views range_read<T>() as backing;
    owns *it;
    projects read_item<T>(result) from backing;
    ensures click::rust::vec::source(*it) == click::rust::vec::source(old(*it));
    ensures 0u64 < click::rust::vec::remaining(old(*it)) implies
        click::rust::vec::position(*it) == click::rust::vec::position(old(*it)) + 1;
    ensures click::rust::vec::remaining(old(*it)) == 0u64 implies
        click::rust::vec::position(*it) == click::rust::vec::position(old(*it));
    ensures (match result {
        Option::None => click::rust::vec::get(click::rust::vec::source(old(*it)), click::rust::vec::position(old(*it))),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(click::rust::vec::source(old(*it)), click::rust::vec::position(old(*it)));
    ensures click::rust::vec::remaining(old(*it)) == 0u64 implies click::rust::vec::remaining(*it) == 0u64;
    ensures 0u64 < click::rust::vec::remaining(old(*it)) implies
        click::rust::vec::remaining(*it) == click::rust::vec::remaining(old(*it)) - 1;
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::remaining(old(*it)) == 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < click::rust::vec::remaining(old(*it));
}

fn Iter::next::on_expiry<T>(slot: Option<&T>) {
    consumes read_item<T>(slot);
}

resource write_slot<T>(p: *mut T) { owns *p; owns T(*p); }

resource write_item<T>(value: Option<&mut T>) {
    match value {
        Option::None => {},
        Option::Some(p) => { owns write_slot<T>(p); },
    }
}

// The range stays suspended. Only the cursor changes on next. The
// yielded owner moves intact, leaving earlier items outside the write set.
fn IterMut::next<T>(it: &mut IterMut<T>) -> Option<&mut T> {
    owns *it;
    moves_out write_item<T>(result);
    ensures click::rust::vec::source_mut(*it) == click::rust::vec::source_mut(old(*it));
    ensures 0u64 < click::rust::vec::remaining_mut(old(*it)) implies
        click::rust::vec::position_mut(*it) == click::rust::vec::position_mut(old(*it)) + 1;
    ensures click::rust::vec::remaining_mut(old(*it)) == 0u64 implies
        click::rust::vec::position_mut(*it) == click::rust::vec::position_mut(old(*it));
    ensures (match result {
        Option::None => click::rust::vec::get(click::rust::vec::source_mut(old(*it)), click::rust::vec::position_mut(old(*it))),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(click::rust::vec::source_mut(old(*it)), click::rust::vec::position_mut(old(*it)));
    ensures click::rust::vec::remaining_mut(old(*it)) == 0u64 implies
        click::rust::vec::remaining_mut(*it) == 0u64;
    ensures 0u64 < click::rust::vec::remaining_mut(old(*it)) implies
        click::rust::vec::remaining_mut(*it) == click::rust::vec::remaining_mut(old(*it)) - 1;
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::remaining_mut(old(*it)) == 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < click::rust::vec::remaining_mut(old(*it));
}

// The original receiver stays live even when the cursor is gone.
// Apply the saved index to the current sequence to retain other edits.
fn IterMut::next::on_expiry<T>(v: &mut Vec<T>, slot: Option<&mut T>, before: IterMut<T>) {
    owns *v;
    ensures click::rust::vec::len(*v) == old(click::rust::vec::len(*v));
    moves_in write_item<T>(slot);
    ensures *v == match slot {
        Option::None => old(*v),
        Option::Some(p) => click::rust::vec::set(old(*v), click::rust::vec::position_mut(before), old(*p)),
    };
}


// An optional element loan suspends the vector even when its tag has
// not yet been inspected. None returns the original sequence intact.
abstract resource optional_loan<T>(v: *mut Vec<T>, i: usize, before: Vec<T>);

fn Vec::get<T>(v: &Vec<T>, i: usize) -> Option<&T> {
    views *v;
    views Vec<T>(*v) as backing;
    projects read_item<T>(result) from backing;
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::len(old(*v)) <= i;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        i < click::rust::vec::len(old(*v));
    ensures (match result {
        Option::None => click::rust::vec::get(old(*v), i),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(old(*v), i);
}

fn Vec::get::on_expiry<T>(v: &Vec<T>, i: usize, slot: Option<&T>) {
    views *v;
    consumes read_item<T>(slot);
}

fn Vec::get_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    owns *v;
    consumes Vec<T>(*v);
    produces optional_loan<T>(v, i, old(*v));
    moves_out write_item<T>(result);
    ensures *v == old(*v);
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::len(old(*v)) <= i;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        i < click::rust::vec::len(old(*v));
    ensures (match result {
        Option::None => click::rust::vec::get(old(*v), i),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(old(*v), i);
}

fn Vec::get_mut::on_expiry<T>(v: &mut Vec<T>, i: usize, slot: Option<&mut T>, before: Vec<T>) {
    owns *v;
    consumes optional_loan<T>(v, i, before);
    moves_in write_item<T>(slot);
    produces Vec<T>(*v);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
    ensures *v == match slot {
        Option::None => before,
        Option::Some(p) => click::rust::vec::set(before, i, old(*p)),
    };
}

fn Vec::first<T>(v: &Vec<T>) -> Option<&T> {
    views *v;
    views Vec<T>(*v) as backing;
    projects read_item<T>(result) from backing;
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::len(old(*v)) <= 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < click::rust::vec::len(old(*v));
    ensures (match result {
        Option::None => click::rust::vec::get(old(*v), 0u64),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(old(*v), 0u64);
}

fn Vec::first::on_expiry<T>(v: &Vec<T>, slot: Option<&T>) {
    views *v;
    consumes read_item<T>(slot);
}

fn Vec::last<T>(v: &Vec<T>) -> Option<&T> {
    views *v;
    views Vec<T>(*v) as backing;
    projects read_item<T>(result) from backing;
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::len(old(*v)) <= 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < click::rust::vec::len(old(*v));
    ensures 0u64 < click::rust::vec::len(old(*v)) implies (match result {
        Option::None => click::rust::vec::get(old(*v), click::rust::vec::len(old(*v)) - 1),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(old(*v), click::rust::vec::len(old(*v)) - 1);
}

fn Vec::last::on_expiry<T>(v: &Vec<T>, slot: Option<&T>) {
    views *v;
    consumes read_item<T>(slot);
}

fn Vec::first_mut<T>(v: &mut Vec<T>) -> Option<&mut T> {
    owns *v;
    consumes Vec<T>(*v);
    produces optional_loan<T>(v, 0u64, old(*v));
    moves_out write_item<T>(result);
    ensures *v == old(*v);
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::len(old(*v)) <= 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < click::rust::vec::len(old(*v));
    ensures (match result {
        Option::None => click::rust::vec::get(old(*v), 0u64),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(old(*v), 0u64);
}

fn Vec::first_mut::on_expiry<T>(v: &mut Vec<T>, slot: Option<&mut T>, before: Vec<T>) {
    owns *v;
    consumes optional_loan<T>(v, 0u64, before);
    moves_in write_item<T>(slot);
    produces Vec<T>(*v);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
    ensures *v == match slot {
        Option::None => before,
        Option::Some(p) => click::rust::vec::set(before, 0u64, old(*p)),
    };
}

abstract resource last_loan<T>(v: *mut Vec<T>, before: Vec<T>);

fn Vec::last_mut<T>(v: &mut Vec<T>) -> Option<&mut T> {
    owns *v;
    consumes Vec<T>(*v);
    produces last_loan<T>(v, old(*v));
    moves_out write_item<T>(result);
    ensures *v == old(*v);
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        click::rust::vec::len(old(*v)) <= 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < click::rust::vec::len(old(*v));
    ensures 0u64 < click::rust::vec::len(old(*v)) implies (match result {
        Option::None => click::rust::vec::get(old(*v), click::rust::vec::len(old(*v)) - 1),
        Option::Some(p) => *p,
    }) == click::rust::vec::get(old(*v), click::rust::vec::len(old(*v)) - 1);
}

fn Vec::last_mut::on_expiry<T>(v: &mut Vec<T>, slot: Option<&mut T>, before: Vec<T>) {
    owns *v;
    consumes last_loan<T>(v, before);
    moves_in write_item<T>(slot);
    produces Vec<T>(*v);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
    ensures click::rust::vec::len(before) <= 0u64 implies *v == before;
    ensures 0u64 < click::rust::vec::len(before) implies *v == match slot {
        Option::None => before,
        Option::Some(p) => click::rust::vec::set(before, click::rust::vec::len(before) - 1, old(*p)),
    };
}
