template<class T> std::span<T>::span(const std::span<T>& source) {
    views std_span_data(source);
    views std_span_size(source);
    consumes uninitialized(this[0..1]);
    produces this[0..1];
    ensures std_span_data(this) == std_span_data(source);
    ensures std_span_size(this) == std_span_size(source);
}

template<class T> bool std::span<T>::empty() const {
    views std_span_size(this);
    ensures std_span_size(this) == 0u64 implies result;
    ensures std_span_size(this) != 0u64 implies not result;
}
