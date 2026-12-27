struct s { int n; };
void grow(struct s *h, int *b);
int f(struct s *h, int *b) { int i = 0; while (i < 1) { i = i + 1; grow(h, b); } return 0; }
