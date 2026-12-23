extern "C" __int128 own(__int128, __int128) noexcept { return 5; }
#pragma weak __divti3 = own
int f(__int128 a, __int128 b) noexcept { return (int)(a / b); }
