struct s { int a; int b; };
int go(void) { return sizeof(struct s); }
int no0(struct s *p) { return 0; }
