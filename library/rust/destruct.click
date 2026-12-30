// The domain of the consuming function at an abstract Rust type.
// No axiom follows from owning a value. A concrete receiver selects
// the preconditions of its consuming contract instead.
function ready<T>(value: T) -> Bool;
