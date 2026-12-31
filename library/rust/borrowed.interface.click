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

// Each half authorizes only its own relative indices. Shared halves
// keep a projection of the source until both are finished.
abstract resource half_read<T>(s: SliceRef<T>);
resource half_hold<T>(s: SliceRef<T>) { views half_read<T>(s); }
resource half_slot<T>(p: *const T) { views *p; views T(*p); }

fn Vec::split_at<T>(v: &Vec<T>, mid: usize) -> (SliceRef<T>, SliceRef<T>) {
    views *v;
    views Vec<T>(*v) as backing;
    requires mid <= click::rust::vec::len(*v);
    projects half_hold<T>(result.0) from backing;
    projects half_hold<T>(result.1) from backing;
    ensures click::rust::vec::read_elements<T>(result.0) == old(*v);
    ensures click::rust::vec::read_elements<T>(result.1) == old(*v);
    ensures result.0 == click::rust::vec::partition(old(*v), mid, 0u64);
    ensures result.1 == click::rust::vec::partition(old(*v), mid, 1u64);
    ensures click::rust::vec::offset<T>(result.0) == 0u64;
    ensures click::rust::vec::width<T>(result.0) == mid;
    ensures click::rust::vec::offset<T>(result.1) == mid;
    ensures click::rust::vec::width<T>(result.1) == click::rust::vec::len(old(*v)) - mid;
}

// A returned child can hide the original range. Recover its logical
// descriptor from the same entry values, with no permission to use it.
fn Vec::split_at::snapshot<T>(v: &Vec<T>, mid: usize) -> (SliceRef<T>, SliceRef<T>) {
    views *v;
    ensures result.0 == click::rust::vec::partition(old(*v), mid, 0u64);
    ensures result.1 == click::rust::vec::partition(old(*v), mid, 1u64);
    ensures click::rust::vec::offset<T>(result.0) == 0u64;
    ensures click::rust::vec::offset<T>(result.1) == mid;
}

fn Vec::split_at::on_expiry<T>(v: &Vec<T>, mid: usize, slot: (SliceRef<T>, SliceRef<T>)) {
    views *v;
    consumes half_hold<T>(slot.0);
    consumes half_hold<T>(slot.1);
}

fn SliceRef::index<T>(s: SliceRef<T>, i: usize) -> &T {
    views half_read<T>(s) as backing;
    requires i < click::rust::vec::width<T>(s);
    projects half_slot<T>(result) from backing;
    ensures *result == click::rust::vec::get(click::rust::vec::read_elements<T>(s), click::rust::vec::offset<T>(s) + i);
}

fn SliceRef::index::on_expiry<T>(s: SliceRef<T>, i: usize, slot: &T) {
    consumes half_slot<T>(slot);
}

// A half can lend one slot at a time. The parent needs both permissions
// back to restore the buffer. Each write uses the current sequence, so
// ending either loan preserves all earlier writes through its sibling.
abstract resource part<T>(v: *mut Vec<T>, s: SliceMut<T>);
abstract resource part_loan<T>(v: *mut Vec<T>, s: SliceMut<T>, i: usize, slot: *mut T);

fn Vec::split_at_mut<T>(v: &mut Vec<T>, mid: usize) -> (SliceMut<T>, SliceMut<T>) {
    owns *v;
    consumes Vec<T>(*v);
    requires mid <= click::rust::vec::len(*v);
    produces part<T>(v, result.0);
    produces part<T>(v, result.1);
    ensures *v == old(*v);
    ensures result.0 == click::rust::vec::partition_mut(old(*v), mid, 0u64);
    ensures result.1 == click::rust::vec::partition_mut(old(*v), mid, 1u64);
    ensures click::rust::vec::offset_mut<T>(result.0) == 0u64;
    ensures click::rust::vec::width_mut<T>(result.0) == mid;
    ensures click::rust::vec::offset_mut<T>(result.1) == mid;
    ensures click::rust::vec::width_mut<T>(result.1) == click::rust::vec::len(old(*v)) - mid;
}

// A returned child can hide the original range. Recover its logical
// descriptor from the same entry values, with no permission to use it.
fn Vec::split_at_mut::snapshot<T>(v: &Vec<T>, mid: usize) -> (SliceMut<T>, SliceMut<T>) {
    views *v;
    ensures result.0 == click::rust::vec::partition_mut(old(*v), mid, 0u64);
    ensures result.1 == click::rust::vec::partition_mut(old(*v), mid, 1u64);
    ensures click::rust::vec::offset_mut<T>(result.0) == 0u64;
    ensures click::rust::vec::offset_mut<T>(result.1) == mid;
}

fn Vec::split_at_mut::on_expiry<T>(v: &mut Vec<T>, mid: usize, slot: (SliceMut<T>, SliceMut<T>), before: Vec<T>) {
    owns *v;
    consumes part<T>(v, slot.0);
    consumes part<T>(v, slot.1);
    produces Vec<T>(*v);
    ensures *v == old(*v);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
}

fn SliceMut::index_mut<T>(s: SliceMut<T>, i: usize, v: &mut Vec<T>) -> &mut T {
    owns *v;
    consumes part<T>(v, s);
    requires i < click::rust::vec::width_mut<T>(s);
    produces part_loan<T>(v, s, i, result);
    produces *result;
    moves_out T(*result);
    ensures *v == old(*v);
    ensures *result == click::rust::vec::get(old(*v), click::rust::vec::offset_mut<T>(s) + i);
}

fn SliceMut::index_mut::on_expiry<T>(s: SliceMut<T>, i: usize, v: &mut Vec<T>, slot: &mut T) {
    owns *v;
    consumes part_loan<T>(v, s, i, slot);
    consumes *slot;
    moves_in T(*slot);
    produces part<T>(v, s);
    ensures *v == click::rust::vec::set(old(*v), click::rust::vec::offset_mut<T>(s) + i, old(*slot));
    ensures click::rust::vec::len(*v) == click::rust::vec::len(old(*v));
}

// A relative split keeps the original coordinates and borrows its parent.
fn SliceRef::split_at<T>(s: SliceRef<T>, mid: usize) -> (SliceRef<T>, SliceRef<T>) {
    views half_read<T>(s) as backing;
    requires mid <= click::rust::vec::width<T>(s);
    projects half_hold<T>(result.0) from backing;
    projects half_hold<T>(result.1) from backing;
    ensures click::rust::vec::read_elements<T>(result.0) == click::rust::vec::read_elements<T>(s);
    ensures click::rust::vec::read_elements<T>(result.1) == click::rust::vec::read_elements<T>(s);
    ensures click::rust::vec::offset<T>(result.0) == click::rust::vec::offset<T>(s);
    ensures click::rust::vec::width<T>(result.0) == mid;
    ensures click::rust::vec::offset<T>(result.1) == click::rust::vec::offset<T>(s) + mid;
    ensures click::rust::vec::width<T>(result.1) == click::rust::vec::width<T>(s) - mid;
}

fn SliceRef::split_at::on_expiry<T>(s: SliceRef<T>, mid: usize, slot: (SliceRef<T>, SliceRef<T>)) {
    consumes half_hold<T>(slot.0);
    consumes half_hold<T>(slot.1);
}

// Only the selected projection crosses the boundary.
fn Vec::split_at::end_half<T>(v: &Vec<T>, mid: usize, slot: SliceRef<T>) {
    views *v;
    consumes half_hold<T>(slot);
}

fn Vec::split_at::half<T>(v: &Vec<T>, mid: usize) -> SliceRef<T> {
    views *v;
    views Vec<T>(*v) as backing;
    requires mid <= click::rust::vec::len(*v);
    projects half_hold<T>(result) from backing;
}

fn Vec::split_at::half::on_expiry<T>(v: &Vec<T>, mid: usize, slot: SliceRef<T>) {
    views *v;
    consumes half_hold<T>(slot);
}

// A relative split keeps the original coordinates and borrows its parent.
fn SliceMut::split_at_mut<T>(s: SliceMut<T>, mid: usize, v: &mut Vec<T>) -> (SliceMut<T>, SliceMut<T>) {
    consumes part<T>(v, s);
    requires mid <= click::rust::vec::width_mut<T>(s);
    produces part<T>(v, result.0);
    produces part<T>(v, result.1);
    ensures click::rust::vec::offset_mut<T>(result.0) == click::rust::vec::offset_mut<T>(s);
    ensures click::rust::vec::width_mut<T>(result.0) == mid;
    ensures click::rust::vec::offset_mut<T>(result.1) == click::rust::vec::offset_mut<T>(s) + mid;
    ensures click::rust::vec::width_mut<T>(result.1) == click::rust::vec::width_mut<T>(s) - mid;
}

fn SliceMut::split_at_mut::on_expiry<T>(s: SliceMut<T>, mid: usize, v: &mut Vec<T>, slot: (SliceMut<T>, SliceMut<T>)) {
    consumes part<T>(v, slot.0);
    consumes part<T>(v, slot.1);
    produces part<T>(v, s);
}

// Account for the discarded permission until the returned half expires.
abstract resource retired_half<T>(v: *mut Vec<T>, mid: usize);

fn Vec::split_at_mut::end_half<T>(v: &mut Vec<T>, mid: usize, slot: SliceMut<T>) {
    owns *v;
    consumes part<T>(v, slot);
    produces retired_half<T>(v, mid);
    ensures *v == old(*v);
}

fn Vec::split_at_mut::half<T>(v: &mut Vec<T>, mid: usize) -> SliceMut<T> {
    owns *v;
    consumes Vec<T>(*v);
    requires mid <= click::rust::vec::len(*v);
    produces part<T>(v, result);
    produces retired_half<T>(v, mid);
    ensures *v == old(*v);
}

fn Vec::split_at_mut::half::on_expiry<T>(v: &mut Vec<T>, mid: usize, slot: SliceMut<T>, before: Vec<T>) {
    owns *v;
    consumes part<T>(v, slot);
    consumes retired_half<T>(v, mid);
    produces Vec<T>(*v);
    ensures *v == old(*v);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
}

// A returning split path leaves one root loan outstanding. End each
// intermediate shared view and each unused child without restoring a parent.
fn SliceRef::split_at::end_half<T>(slot: SliceRef<T>) {
    consumes half_hold<T>(slot);
}

// The root already accounts for recovery of the vector. Dropping an
// unused descendant grants no additional right to recover it.
fn SliceMut::split_at_mut::end_half<T>(v: &mut Vec<T>, slot: SliceMut<T>) {
    owns *v;
    consumes part<T>(v, slot);
    ensures *v == old(*v);
}
