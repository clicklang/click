resource cell(p: int32*) { field held: int32; owns *p; owns allocation(p, 4); fact *p == held; }
verifying "t.c";
void drop(int32* p) { consumes c: cell(p); } by { unfold(c); step_until(function.exit); close(); }
