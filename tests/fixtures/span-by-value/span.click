verifying "span-probe.cpp";

bool is_empty(std::span<int> span) {
    ensures old(std_span_size(span)) == 0u64 implies result;
    ensures old(std_span_size(span)) != 0u64 implies not result;
}

bool probe(const std::span<int>& source) {
    views std_span_data(source);
    views std_span_size(source);
    ensures std_span_size(source) == 0u64 implies result;
    ensures std_span_size(source) != 0u64 implies not result;
}
