verifying "s.c";
verifying "u8.c";
void set(struct s *q) { owns q->a; owns q->b; ensures q->a == 2; ensures q->b == 3; }
int32 f() { ensures result == 5; }
