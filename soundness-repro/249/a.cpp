template<class T> int g(T x) noexcept { return 1; }
int ga() noexcept { return g<int>(0); }
