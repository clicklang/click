verifying "m_list_store.c";
resource list_at(p: struct node*) {
    field items: List<int32>;
    match items {
        List::Nil => { fact p == 0; },
        List::Cons(value, rest) => { owns *p; owns tail: list_at(p->next); fact p != 0; fact p->value == value; fact tail.items == rest; },
    }
}
void touch(int* q) { owns *q; } by { step_until(function.exit); close(); }
void eat(struct node* n) { consumes l: list_at(n); } by { step_until(function.exit); close(); }
int32 f(struct node* n, int32* q) { consumes l: list_at(n); owns *q; ensures result == 0; } by { have separate(memory(*q), l) by { close(); } step_until(call(eat, 0).entry); step_until(function.exit); have separate(memory(*q), at(call(eat, 0).entry, l)) by { close(); } close(); }
