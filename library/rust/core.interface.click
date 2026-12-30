// The contracts of the Rust core and alloc methods an import calls, as
// generic `extern fn` blocks over their type parameters. This file is not
// a module: the Rust importer appends it to a sidecar when an import calls
// one of its methods, and each block is written out at each type a
// call names, `Vec::push<u32>`, as a sidecar's generic function is. A block
// no call names is dropped. An instance takes its declaration's parameter
// names by position.
//
// The `Vec` contracts state each call's effect on the library's `Vec<T>`
// value (`library/rust/vec.click`). A vector holds at most `u64::MAX`
// elements, the length `vec::len` can state, and `push` requires room below
// it; Rust's own bound is smaller (a vector of `u8` holds at most
// `isize::MAX` elements), so a proof that meets this requirement is sound
// only up to Rust's allocation limit, which aborts rather than returns.

// One opaque owner covers the backing storage and the resources T(x)
// of exactly the initialized elements, including zero-sized elements.
// Reallocation replaces the storage inside this owner. No operation
// exposes a separate owner for spare capacity or for a shared read.
type Vec<T> {
    abstract;
}

// Follow active enum fields and the live elements of nested collections
// to checked cleanup. The vector owns the backing storage and those values.
fn Vec::drop<T>(v: Vec<T>) {
    consumes Vec<T>(v);
    requires forall (i: usize) { i < click::rust::vec::len(v) implies Destruct::ready<T>(click::rust::vec::get(v, i)) };
}

fn Vec::new<T>() -> Vec<T> {
    produces Vec<T>(result);
    ensures click::rust::vec::len(result) == 0u64;
}

// The capacity is outside the model: the vector is empty.
fn Vec::with_capacity<T>(capacity: usize) -> Vec<T> {
    produces Vec<T>(result);
    ensures click::rust::vec::len(result) == 0u64;
}

// The vector may reallocate. The incoming element moves intact, so a
// box it contains keeps its allocation and the data at that address.
// Give the length and element facts directly as well as the new value.
fn Vec::push<T>(v: &mut Vec<T>, x: T) {
    owns *v;
    consumes Vec<T>(*v);
    moves_in T(x);
    produces Vec<T>(*v);
    requires click::rust::vec::len(*v) < 18446744073709551615u64;
    ensures *v == click::rust::vec::push(old(*v), x);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(old(*v)) + 1;
    ensures click::rust::vec::get(*v, click::rust::vec::len(old(*v))) == x;
    ensures forall (k: usize) { k < click::rust::vec::len(old(*v)) implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k) };
}

// Move the last live element to the result, leaving the shortened
// prefix in the vector. An empty pop transfers no element.
fn Vec::pop<T>(v: &mut Vec<T>) -> Option<T> {
    owns *v;
    consumes Vec<T>(*v);
    produces Vec<T>(*v);
    moves_out Option<T>(result);
    ensures click::rust::vec::len(old(*v)) == 0u64 implies *v == old(*v);
    ensures click::rust::vec::len(old(*v)) == 0u64 implies result == Option<T>::None;
    ensures 0u64 < click::rust::vec::len(old(*v)) implies click::rust::vec::len(*v) == click::rust::vec::len(old(*v)) - 1;
    ensures 0u64 < click::rust::vec::len(old(*v)) implies result == Option<T>::Some(click::rust::vec::get(old(*v), click::rust::vec::len(*v)));
    ensures forall (k: usize) { k < click::rust::vec::len(*v) implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k) };
}

fn Vec::remove<T>(v: &mut Vec<T>, index: usize) -> T {
    owns *v;
    consumes Vec<T>(*v);
    requires index < click::rust::vec::len(*v);
    produces Vec<T>(*v);
    moves_out T(result);
    ensures result == click::rust::vec::get(old(*v), index);
    ensures click::rust::vec::len(*v) == click::rust::vec::len(old(*v)) - 1;
    ensures forall (k: usize) { k < index implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k) };
    ensures forall (k: usize) { index <= k and k < click::rust::vec::len(*v) implies click::rust::vec::get(*v, k) == click::rust::vec::get(old(*v), k + 1) };
}

fn Vec::len<T>(v: &Vec<T>) -> usize {
    views *v;
    views Vec<T>(*v);
    ensures result == click::rust::vec::len(old(*v));
}

// The deque owns its storage and the resources of every live element
// in logical order, including when the buffer is split across two runs.
type VecDeque<T> {
    abstract;
}

fn VecDeque::drop<T>(v: VecDeque<T>) {
    consumes VecDeque<T>(v);
    requires forall (i: usize) { i < click::rust::deque::count(v) implies Destruct::ready<T>(click::rust::deque::item(v, i)) };
}

fn VecDeque::new<T>() -> VecDeque<T> {
    produces VecDeque<T>(result);
    ensures click::rust::deque::count(result) == 0u64;
}

fn VecDeque::len<T>(v: &VecDeque<T>) -> usize {
    views *v;
    views VecDeque<T>(*v);
    ensures result == click::rust::deque::count(old(*v));
}

// Moving at the front shifts the logical indices of the retained items.
fn VecDeque::push_front<T>(v: &mut VecDeque<T>, x: T) {
    owns *v;
    consumes VecDeque<T>(*v);
    moves_in T(x);
    produces VecDeque<T>(*v);
    requires click::rust::deque::count(*v) < 18446744073709551615u64;
    ensures click::rust::deque::count(*v) == click::rust::deque::count(old(*v)) + 1;
    ensures click::rust::deque::item(*v, 0u64) == x;
    ensures forall (k: usize) { k < click::rust::deque::count(old(*v)) implies click::rust::deque::item(*v, k + 1) == click::rust::deque::item(old(*v), k) };
}

fn VecDeque::pop_front<T>(v: &mut VecDeque<T>) -> Option<T> {
    owns *v;
    consumes VecDeque<T>(*v);
    produces VecDeque<T>(*v);
    moves_out Option<T>(result);
    ensures click::rust::deque::count(old(*v)) == 0u64 implies *v == old(*v);
    ensures click::rust::deque::count(old(*v)) == 0u64 implies result == Option<T>::None;
    ensures 0u64 < click::rust::deque::count(old(*v)) implies click::rust::deque::count(*v) == click::rust::deque::count(old(*v)) - 1;
    ensures 0u64 < click::rust::deque::count(old(*v)) implies result == Option<T>::Some(click::rust::deque::item(old(*v), 0u64));
    ensures forall (k: usize) { k < click::rust::deque::count(*v) implies click::rust::deque::item(*v, k) == click::rust::deque::item(old(*v), k + 1) };
}

// Moving at the back preserves the logical indices of the retained items.
fn VecDeque::push_back<T>(v: &mut VecDeque<T>, x: T) {
    owns *v;
    consumes VecDeque<T>(*v);
    moves_in T(x);
    produces VecDeque<T>(*v);
    requires click::rust::deque::count(*v) < 18446744073709551615u64;
    ensures click::rust::deque::count(*v) == click::rust::deque::count(old(*v)) + 1;
    ensures click::rust::deque::item(*v, click::rust::deque::count(old(*v))) == x;
    ensures forall (k: usize) { k < click::rust::deque::count(old(*v)) implies click::rust::deque::item(*v, k) == click::rust::deque::item(old(*v), k) };
}

fn VecDeque::pop_back<T>(v: &mut VecDeque<T>) -> Option<T> {
    owns *v;
    consumes VecDeque<T>(*v);
    produces VecDeque<T>(*v);
    moves_out Option<T>(result);
    ensures click::rust::deque::count(old(*v)) == 0u64 implies *v == old(*v);
    ensures click::rust::deque::count(old(*v)) == 0u64 implies result == Option<T>::None;
    ensures 0u64 < click::rust::deque::count(old(*v)) implies click::rust::deque::count(*v) == click::rust::deque::count(old(*v)) - 1;
    ensures 0u64 < click::rust::deque::count(old(*v)) implies result == Option<T>::Some(click::rust::deque::item(old(*v), click::rust::deque::count(*v)));
    ensures forall (k: usize) { k < click::rust::deque::count(*v) implies click::rust::deque::item(*v, k) == click::rust::deque::item(old(*v), k) };
}

// `<[T]>::swap(s, a, b)`: it owns the slice, Rust panics unless both
// indices are in bounds, and the two elements are exchanged while every
// other element is unchanged.
fn slice::swap<T>(s: &mut [T], a: usize, b: usize) {
    owns *s;
    requires a < s.len();
    requires b < s.len();
    ensures s[a] == old(s[b]);
    ensures s[b] == old(s[a]);
    ensures forall (k: usize) { k < s.len() and k != a and k != b implies s[k] == old(s[k]) };
}

// `<[T]>::split_at(s, mid)`: Rust panics unless `mid <= s.len()`, and the
// result is the pair of subslices `s[..mid]` and `s[mid..]`. A shared slice
// owns nothing, so the call reads no memory and lends none.
fn slice::split_at<T>(s: &[T], mid: usize) -> (&[T], &[T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}

// `<[T]>::split_at_mut(s, mid)`: as `split_at`, on a mutable slice. A
// reference is the address of the place it borrows, and rustc has checked
// the borrows, so the caller's `owns *s` covers writes through either half
// (`left[i]` is `s[i]`, `right[j]` is `s[mid + j]`) and passing a half on
// lends a sub-range of what the caller holds; the call itself reads and
// writes no memory.
fn slice::split_at_mut<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    requires mid <= s.len();
    ensures result == (s[..mid], s[mid..]);
}

// `Option::unwrap(o)` and `Option::expect(o, message)`: Rust panics unless
// `o` is `Some`, whose payload is the result. `expect`'s message serves the
// panic alone and is not passed. The successful call moves the option's
// active payload to the result, including its type resource.
fn Option::unwrap<T>(o: Option<T>) -> T {
    moves_in Option<T>(o);
    moves_out T(result);
    requires o != Option<T>::None;
    ensures o == Option<T>::Some(result);
    ensures forall (v: T) { o == Option<T>::Some(v) implies result == old(v) };
}

fn Option::expect<T>(o: Option<T>) -> T {
    moves_in Option<T>(o);
    moves_out T(result);
    requires o != Option<T>::None;
    ensures o == Option<T>::Some(result);
    ensures forall (v: T) { o == Option<T>::Some(v) implies result == old(v) };
}

// `Option::take(o)` is `mem::replace(o, None)`: the option moves out and
// `None` is left in its place.
fn Option::take<T>(o: &mut Option<T>) -> Option<T> {
    owns *o;
    ensures result == old(*o);
    ensures *o == Option<T>::None;
}

// `Option::unwrap_or(o, d)` takes both arguments. It returns the payload
// or the default, dropping the unused default in the first case.
fn Option::unwrap_or<T>(o: Option<T>, d: T) -> T {
    consumes Option<T>(o);
    consumes T(d);
    produces T(result);
    requires o != Option<T>::None implies Destruct::ready<T>(d);
    ensures result == click::rust::option::unwrap_or(o, d);
    ensures forall (v: T) { o == Option<T>::Some(v) implies result == old(v) };
    ensures o == Option<T>::None implies result == d;
}

// `Result::unwrap(r)` and `Result::expect(r, message)`: Rust panics unless
// `r` is `Ok`, whose payload is the result.
fn Result::unwrap<T, E>(r: Result<T, E>) -> T {
    consumes Result<T, E>(r);
    produces T(result);
    requires exists (value: T) { r == Result<T, E>::Ok(value) };
    ensures r == Result<T, E>::Ok(result);
    ensures forall (v: T) { r == Result<T, E>::Ok(v) implies result == old(v) };
}

fn Result::expect<T, E>(r: Result<T, E>) -> T {
    consumes Result<T, E>(r);
    produces T(result);
    requires exists (value: T) { r == Result<T, E>::Ok(value) };
    ensures r == Result<T, E>::Ok(result);
    ensures forall (v: T) { r == Result<T, E>::Ok(v) implies result == old(v) };
}

// Ok moves the payload and drops the default. Err moves the default
// and drops the error that was stored in the receiver.
fn Result::unwrap_or<T, E>(r: Result<T, E>, d: T) -> T {
    consumes Result<T, E>(r);
    consumes T(d);
    produces T(result);
    requires (match r { Result::Ok(v) => true, Result::Err(e) => false }) implies Destruct::ready<T>(d);
    requires forall (error: E) { r == Result<T, E>::Err(error) implies Destruct::ready<E>(error) };
    ensures result == click::rust::result::unwrap_or(r, d);
    ensures forall (v: T) { r == Result<T, E>::Ok(v) implies result == old(v) };
    ensures (match r { Result::Ok(v) => false, Result::Err(e) => true }) implies result == d;
}

// What holding a `Box<T>` holds: its allocation, `sizeof(T)` bytes, the `T`
// in it, and what that `T` owns, `T(*self)`: nothing for a scalar or a `Copy`
// type, the inner box's resource for a box of a box. `self` is the box, its
// address. A box moved into a function is consumed from the caller, and one
// moved out is produced for it. A box of a
// zero-sized `T` owns a zero-byte allocation, and its `*self` is the empty
// range.
type Box<T> {
    owns allocation(self, sizeof(T));
    owns *self;
    owns T(*self);
}

// A `Box<T>` owns its allocation, `sizeof(T)` bytes, and the value in it,
// and it is never null. `Box::new(x)` moves `x` into a new allocation the
// box owns. Allocation failure aborts the program rather than returning.
// For a zero-sized `T` Rust calls no allocator and returns a dangling,
// aligned, non-null pointer; the box's allocation is then zero bytes, which
// owns nothing and whose address may be another zero-sized box's.
fn Box::new<T>(x: T) -> Box<T> {
    allocates(result, sizeof(T));
    moves_in T(x);
    produces *result;
    produces T(*result);
    ensures result != 0;
    ensures aligned(result, alignof(T));
    ensures *result == x;
}

// `core::mem::drop(x)` drops `x`, consuming what it owns, `T(x)`: nothing
// for a scalar or a `Copy` type, the box's resource for a box, what its
// fields own for a generic struct with no box field. It is the abstract
// drop: dropping a value of a type parameter or of such a struct is this
// call, whether the value is a local or the value in a box, which a box's
// drop drops before `Box::drop` frees the box.
// Its domain is the same for an explicit call and scope exit. A move
// transfers the resource without establishing this precondition.
fn mem::drop<T>(x: T) {
    consumes T(x);
    requires Destruct::ready<T>(x);
    ensures true;
}

// `<Box<T> as Drop>::drop(b)` frees the box's allocation, after its value
// was dropped or moved out: it needs the storage, initialized or not, and
// no alignment, which a free does not read.
fn Box::drop<T>(b: Box<T>) {
    consumes allocation(b, sizeof(T));
    consumes uninitialized(*b);
}

// Exchange the two initialized places without copying or dropping either
// value. Ownership of each payload follows its value to the other place.
fn mem::swap<T>(x: &mut T, y: &mut T) {
    owns *x;
    owns *y;
    ensures *x == old(*y);
    ensures *y == old(*x);
}
