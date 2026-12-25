verifying "g.c";
spec enum Opt<T> { Some(T), None, }
int32 fits(uint64 n, uint64 cap) { ensures result != 0 implies match Opt::Some(n) { Opt::Some(x) => to_integer(x) + 1, Opt::None => 0 } <= to_integer(cap); }
