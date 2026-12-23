int main() { int d[2] = {1, 2}; H x{}, y{std::span<int>(d, 2), 0}; bool was = x.s.empty(); bool r = probe(x, y); printf("claim: empty before implies true; before=%d got %d\n", was, r); }
