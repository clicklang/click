verifying "t.c";
void f(struct s *s, int32 i) { owns *s; requires i == 536870912; }
int32 g(struct s *s) { owns *s; ensures result == 0; }
