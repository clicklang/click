verifying "t.cpp";
int64 f(int128 a, int128 b) { requires a == 42; requires b == 6; ensures result == 7; }
