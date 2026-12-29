// Rust indexing and the companion calls at the end of a loan.
// Only an import that uses indexing needs the element view resource.
// The reference reads a cell and what its value holds. Keep the shared
// buffer view available for further reads even when this loan suspends
// the owner. The final reader releases the backing.
resource element_view<Vector, Element>(slot: *const Element, before: Vector) {
    views *slot;
    views Element(*slot);
    views Vector(before);
}

// Rust panics unless the index is in bounds.
fn Vec::index<T>(v: &Vec<T>, i: usize) -> &T {
    views *v;
    views Vec<T>(*v) as backing;
    requires i < click::rust::vec::len(*v);
    projects element_view<Vec<T>, T>(result, old(*v)) from backing;
    ensures *result == click::rust::vec::get(old(*v), i);
}

fn Vec::index::on_expiry<T>(v: &Vec<T>, i: usize, slot: &T) {
    views *v;
    consumes element_view<Vec<T>, T>(slot, *v);
}

// Suspend the buffer owner while keeping the header separate from the
// element slot and its payload. Only the loan can restore the buffer.
abstract resource element_loan<Vector, Element>(owner: *mut Vector, i: usize, slot: *mut Element, before: Vector);

fn Vec::index_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    owns *v;
    consumes Vec<T>(*v);
    requires i < click::rust::vec::len(*v);
    produces element_loan<Vec<T>, T>(v, i, result, old(*v));
    produces *result;
    moves_out T(*result);
    ensures *v == old(*v);
    ensures *result == click::rust::vec::get(old(*v), i);
}

// Return the final value and its resources to the same slot. Here old
// names the state immediately before the loan ends.
fn Vec::index_mut::on_expiry<T>(v: &mut Vec<T>, i: usize, slot: &mut T, before: Vec<T>) {
    consumes element_loan<Vec<T>, T>(v, i, slot, before);
    consumes *slot;
    moves_in T(*slot);
    owns *v;
    produces Vec<T>(*v);
    ensures *v == click::rust::vec::set(before, i, old(*slot));
    ensures click::rust::vec::len(*v) == click::rust::vec::len(before);
    ensures click::rust::vec::get(*v, i) == old(*slot);
    ensures forall (k: usize) { k < click::rust::vec::len(*v) and k != i implies click::rust::vec::get(*v, k) == click::rust::vec::get(before, k) };
}

// The same loan resources apply to a logically indexed ring buffer.
// The owner type is part of the loan, including its expiry contract.
fn VecDeque::index<T>(v: &VecDeque<T>, i: usize) -> &T {
    views *v;
    views VecDeque<T>(*v) as backing;
    requires i < click::rust::deque::count(*v);
    projects element_view<VecDeque<T>, T>(result, old(*v)) from backing;
    ensures *result == click::rust::deque::item(old(*v), i);
}

fn VecDeque::index::on_expiry<T>(v: &VecDeque<T>, i: usize, slot: &T) {
    views *v;
    consumes element_view<VecDeque<T>, T>(slot, *v);
}

fn VecDeque::index_mut<T>(v: &mut VecDeque<T>, i: usize) -> &mut T {
    owns *v;
    consumes VecDeque<T>(*v);
    requires i < click::rust::deque::count(*v);
    produces element_loan<VecDeque<T>, T>(v, i, result, old(*v));
    produces *result;
    moves_out T(*result);
    ensures *v == old(*v);
    ensures *result == click::rust::deque::item(old(*v), i);
}

// Return the final value and its resources to the same slot. Here old
// names the state immediately before the loan ends.
fn VecDeque::index_mut::on_expiry<T>(v: &mut VecDeque<T>, i: usize, slot: &mut T, before: VecDeque<T>) {
    consumes element_loan<VecDeque<T>, T>(v, i, slot, before);
    consumes *slot;
    moves_in T(*slot);
    owns *v;
    produces VecDeque<T>(*v);
    ensures click::rust::deque::count(*v) == click::rust::deque::count(before);
    ensures click::rust::deque::item(*v, i) == old(*slot);
    ensures forall (k: usize) { k < click::rust::deque::count(*v) and k != i implies click::rust::deque::item(*v, k) == click::rust::deque::item(before, k) };
}
