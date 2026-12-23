#include <span>
struct H { std::span<int> s; int k; };
bool probe(H& x, const H& y) noexcept { x.k = y.k; return x.s.empty(); }
