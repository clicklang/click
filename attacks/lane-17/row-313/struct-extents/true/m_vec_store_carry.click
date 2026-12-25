verifying "m_vec_store.c";
resource vec(p: struct node*) { field tag: int32; owns *p; owns (p->next)[0..1]; }
void touch(int* q) { owns *q; } by { step_until(function.exit); close(); }
void eat(struct node* n) { consumes l: vec(n); } by { step_until(function.exit); close(); }
int32 f(struct node* n, int32* q) { consumes l: vec(n); owns *q; ensures result == 0; } by { have separate(memory(*q), l) by { close(); } step_until(call(eat, 0).entry); step_until(function.exit); have separate(memory(*q), at(call(eat, 0).entry, l)) by { close(); } close(); }
