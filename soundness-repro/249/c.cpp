template<class T> T g(T x) noexcept;
int go() noexcept { return g<int>(0); }
