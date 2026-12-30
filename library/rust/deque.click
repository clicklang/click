// The logical sequence from the front of a Rust VecDeque to its back.
// Index zero always names the front, independent of where the backing
// buffer wraps. Capacity, allocation and contiguous storage are private.
type VecDeque<T>;

function count<T>(v: VecDeque<T>) -> uint64;

// Outside the initialized prefix the observation is unspecified.
function item<T>(v: VecDeque<T>, i: uint64) -> T;
