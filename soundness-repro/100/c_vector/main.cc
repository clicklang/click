void wipe(std::vector<unsigned char>& p) noexcept { p.push_back(1); }
int main() { std::vector<unsigned char> v; bool was = v.empty(); bool r = probe(v); printf("claim: empty before implies true; before=%d got %d\n", was, r); }
