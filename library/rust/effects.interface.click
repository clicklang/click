// Structural effects of the Rust library contracts. Paths name resolved
// interfaces. Only the corresponding fn clauses grant or consume resources.
//
// drops C<T>(v) consumes the owner. Each initialized value at an index
// below length(v) must meet its consuming destructor's preconditions.
indexed Vec in "library/rust/vec.click" length click::rust::vec::len element click::rust::vec::get cleanup Vec::drop;
layout Vec global 3 words;
indexed VecDeque in "library/rust/deque.click" length click::rust::deque::count element click::rust::deque::item cleanup VecDeque::drop;

// The operation can move its type arguments without invoking their
// destructors. Its contract still describes all reads and writes.
no_drop mem::swap;

// A total, read-only projection of the entry value.
observer Vec::len;
observer VecDeque::len;

// Handles can be moved without giving up the backing loan. A range can
// split into two handles, a cursor can lend an item past its own address.
range SliceRef shared Vec;
range SliceMut mutable Vec;
cursor Iter shared Vec;
cursor IterMut mutable Vec;

forwards slice::iter;
forwards slice::iter_mut;
forwards Iter::into_iter;
forwards IterMut::into_iter;

// A loan ends at the method's on_expiry contract. A shared receiver
// stays available, a mutable receiver needs an entry snapshot. An
// inherited pointer comes from the parent, a detached item has no live
// receiver at expiry. A range can change handles before expiry.
loan VecDeque::index shared result;
loan VecDeque::index_mut mutable result;
loan Vec::index shared result;
loan Vec::index_mut mutable result;
loan Vec::get shared result;
loan Vec::get_mut mutable result;
loan Vec::first shared result;
loan Vec::first_mut mutable result;
loan Vec::last shared result;
loan Vec::last_mut mutable result;
loan Vec::deref shared without_result;
loan Vec::deref_mut mutable without_result;
loan Vec::split_at shared result;
loan Vec::split_at_mut mutable result;
loan Vec::split_at::half shared result;
loan Vec::split_at_mut::half mutable result;
loan SliceRef::index shared result;
loan SliceMut::index_mut inherited result;
loan SliceRef::split_at shared result;
loan SliceMut::split_at_mut inherited result;
loan Iter::next detached result;
loan IterMut::next detached_mut result;

// A sibling that does not escape is retired with end_half.
split Vec::split_at via SliceRef::split_at;
split Vec::split_at_mut via SliceMut::split_at_mut;

// Rust can select a slice operation through an implicit receiver
// conversion. Its mutability must agree with the conversion's loan.
receiver Vec::get via Vec::deref;
receiver Vec::first via Vec::deref;
receiver Vec::last via Vec::deref;
receiver Vec::split_at via Vec::deref;
receiver Vec::get_mut via Vec::deref_mut;
receiver Vec::first_mut via Vec::deref_mut;
receiver Vec::last_mut via Vec::deref_mut;
receiver Vec::split_at_mut via Vec::deref_mut;
