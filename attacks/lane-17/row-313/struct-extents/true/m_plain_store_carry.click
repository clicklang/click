verifying "m_plain_store.c";
resource plain(p: struct node*) { owns *p; owns (p->next)[0..1]; }
void touch(int* q) { owns *q; } by { step_until(function.exit); close(); }
void eat(struct node* n) { consumes plain(n); } by { step_until(function.exit); close(); }
int32 f(struct node* n, int32* q) { consumes plain(n); owns *q; ensures result == 0; } by { have separate(memory(*q), plain(n)) by { close(); } step_until(call(eat, 0).entry); step_until(function.exit); have separate(memory(*q), at(call(eat, 0).entry, plain(n))) by { close(); } close(); }
