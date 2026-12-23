#include <vector>
void wipe(std::vector<unsigned char>& p) noexcept;
bool probe(std::vector<unsigned char>& x) noexcept { wipe(x); return x.empty(); }
