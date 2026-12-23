int f(int& __restrict a, int& __restrict b) noexcept { a = 1; b = 2; return a; }
