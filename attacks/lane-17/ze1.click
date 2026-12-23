verifying "ze1.c";
int32* f(int32* p) { consumes allocation(p, 4); consumes p[0..1]; if result != 0 { allocates(result, 4); produces result[0..1]; } ensures result != 0 implies result != p; }
