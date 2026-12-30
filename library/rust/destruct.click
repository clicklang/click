// The caller supplies the value preconditions of the consuming operation.
// Ownership and any additional permissions belong to its program contract.
bound Destruct<T> {
    predicate ready(value: T);
}
