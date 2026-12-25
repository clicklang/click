struct node { int value; struct node *next; };
void touch(int *q) { *q = 5; }
void eat(struct node *n) { }
int f(struct node *n, int *q) { *q = 5; eat(n); return 0; }
