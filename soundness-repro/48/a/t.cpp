#include <span>
unsigned long bytes(int* p, unsigned long n) noexcept {
    std::span<int> s(p, n);
    return s.size_bytes();
}
int probe(int* p, unsigned long n) noexcept {
    unsigned long b = bytes(p, n);
    if (n > 4611686018427387903UL) return 0;
    return 1;
}
