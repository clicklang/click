extern "C" { static __int128 __divti3(__int128, __int128) noexcept { return 5; } }
int f() noexcept { __int128 a = 42; __int128 b = 6; return (int)(a / b); }
