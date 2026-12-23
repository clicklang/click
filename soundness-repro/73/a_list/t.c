#include <stdlib.h>
struct node { struct node* next; int32 v; };
void destroy(struct node* p) { if (p == 0) { return; } free(p); }
