verifying "p_q_lists_one_back.c";
resource lst(p: struct node*) { if p != 0 { owns allocation(p, 16); owns *p; owns lst(p->next); } }
resource hl(k: int32) { let q: struct node* where 0 == 0; owns lst(q); }
extern void geth() { produces hl(0); }
void run() { owns hl(0); }
