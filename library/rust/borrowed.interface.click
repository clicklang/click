// A slice reborrow keeps the original owner suspended across iterator moves.
abstract resource range_read<T>();
abstract resource range_write<T>();

fn Vec::deref<T>(v: &Vec<T>) -> SliceRef<T> {
    views *v;
    views Vec<T>(*v);
    produces range_read<T>();
    ensures click::rust::vec::read_elements(result) == old(*v);
}

fn Vec::deref::on_expiry<T>(v: &Vec<T>, slot: SliceRef<T>) {
    views *v;
    consumes range_read<T>();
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
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
}

fn slice::iter<T>(s: SliceRef<T>) -> Iter<T> {
    views range_read<T>();
    ensures click::rust::vec::remaining(result) == click::rust::vec::len(click::rust::vec::read_elements(s));
}

fn slice::iter_mut<T>(s: SliceMut<T>) -> IterMut<T> {
    owns range_write<T>();
    ensures click::rust::vec::remaining_mut(result) == click::rust::vec::len(click::rust::vec::write_elements(s));
}

resource read_slot<T>(p: *const T) { owns *p; owns T(*p); }

resource read_contents<T>(value: Option<&T>) {
    match value {
        Option::None => {},
        Option::Some(p) => { owns read_slot<T>(p); },
    }
}

// Project a view of the conditional payload. The projection itself always
// holds the backing view, including when the iterator is exhausted.
resource read_item<T>(value: Option<&T>) { views read_contents<T>(value); views range_read<T>(); }

fn Iter::next<T>(it: &mut Iter<T>) -> Option<&T> {
    views range_read<T>() as backing;
    owns *it;
    projects read_item<T>(result) from backing;
    ensures click::rust::vec::remaining(old(*it)) == 0u64 implies click::rust::vec::remaining(*it) == 0u64;
    ensures 0u64 < click::rust::vec::remaining(old(*it)) implies click::rust::vec::remaining(*it) == click::rust::vec::remaining(old(*it)) - 1;
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies click::rust::vec::remaining(old(*it)) == 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies 0u64 < click::rust::vec::remaining(old(*it));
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

fn IterMut::next<T>(it: &mut IterMut<T>) -> Option<&mut T> {
    owns range_write<T>();
    owns *it;
    produces write_item<T>(result);
    ensures click::rust::vec::remaining_mut(old(*it)) == 0u64 implies click::rust::vec::remaining_mut(*it) == 0u64;
    ensures 0u64 < click::rust::vec::remaining_mut(old(*it)) implies click::rust::vec::remaining_mut(*it) == click::rust::vec::remaining_mut(old(*it)) - 1;
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies click::rust::vec::remaining_mut(old(*it)) == 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies 0u64 < click::rust::vec::remaining_mut(old(*it));
}

fn IterMut::next::on_expiry<T>(slot: Option<&mut T>) {
    consumes write_item<T>(slot);
}
