verifying "t.c";
resource cell(p: struct node*) { owns *p; }
int32 get(struct node* h) { owns cell(h); ensures result == result; } by { unfold(cell(h)); step_until(function.exit); fold(cell(h)); close(); }
int32 f() { ensures result == result; } by { step(); step(); fold(cell(&n)); step(); unfold(cell(&n)); step_until(function.exit); close(); }
