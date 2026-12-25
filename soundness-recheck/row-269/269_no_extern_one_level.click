verifying "269_no_extern_one_level.c";
resource cells(p: int32*) { owns *p; }
void give(int32* p) { consumes *p; produces cells(p); } by { step(); fold(cells(p)); step_until(function.exit); close(); }
int32 f(int32* y) { consumes *y; ensures result == 7; } by { step(); step(); unfold(cells(y)); step_until(function.exit); close(); }
