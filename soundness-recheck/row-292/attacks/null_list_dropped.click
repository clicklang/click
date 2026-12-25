verifying "null_list_dropped.c";
resource lst(p: struct node*) { if p != 0 { owns allocation(p, 16); owns *p; owns lst(p->next); } }
resource hl(k: int32) { let q: struct node* where 0 == 0; owns lst(q); }
void run(struct node* p) { requires p == 0; consumes lst(p); }
