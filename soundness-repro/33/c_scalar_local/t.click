verifying "t.c";
resource cell(p: int32*) { owns *p; fact *p == 0; }
int32 use() { ensures false; } by {
    step(); step(); fold(cell(&a)); step(); unfold(cell(&a)); close(); }
