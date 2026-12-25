verifying "p.c";
spec enum Opt<T> { Some(T), None, }
uint32 inc(uint32 n) { ensures result == 0 implies match Opt::Some(n) { Opt::Some(x) => x + 1, Opt::None => 1 } == 0; ensures result == 0 implies match Opt::Some(n) { Opt::Some(x) => to_integer(x) + 1, Opt::None => 1 } == 4294967296; }
