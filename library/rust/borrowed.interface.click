// A slice reborrow keeps the original owner suspended across iterator moves.
abstract resource range_read<T>();
abstract resource range_write<T>();

resource range_hold<T>(s: SliceRef<T>) { views range_read<T>(); }

fn Vec::deref<T>(v: &Vec<T>) -> SliceRef<T> {
    views *v;
    views Vec<T>(*v) as backing;
    projects range_hold<T>(result) from backing;
    ensures click::rust::vec::read_elements(result) == old(*v);
}

fn Vec::deref::on_expiry<T>(v: &Vec<T>, slot: SliceRef<T>) {
    views *v;
    consumes range_hold<T>(slot);
}

fn Vec::deref_mut<T>(v: &mut Vec<T>) -> SliceMut<T> {
    owns *v;
    consumes Vec<T>(*v);
    produces range_write<T>();
    ensures *v == old(*v);
    ensures click::rust::vec::write_elements(result) == old(*v);
}

fn Vec::deref_mut::on_expiry<T>(v: &mut Vec<T>, slot: SliceMut<T>, before: Vec<T>) {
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
