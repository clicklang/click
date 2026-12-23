function first<T>(a: T, b: T) -> T { a }

theorem reflexive<T>(value: T) {
    ensures value == value;
}
