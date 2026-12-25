verifying "t.c";
resource cell(p: struct node*) { owns *p; }
void init(struct node* h) { consumes uninitialized(*h); produces cell(h); } by { step_until(function.exit); fold(cell(h)); close(); }
