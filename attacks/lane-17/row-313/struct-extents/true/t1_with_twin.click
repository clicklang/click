verifying "t1_with_twin.c";
resource pair(p: struct node*) { owns *p; owns (p->next)->value; }
void f(struct node* n, int32* q) { owns pair(n); owns *q; ensures separate(pair(n), memory(*q)); } by { have separate(pair(n), memory(*q)) by close(); step(); step(); have separate(at(function.entry, pair(n)), memory(*q)) by close(); step_until(function.exit); close(); }
