# Assign two distinct fields through one pointer parameter

The second store uses the converted value of the inner assignment.

```c filename=members.c
struct node { struct node *left; struct node *right; };
void clear(struct node *p) {
    p->left = p->right = ((void *)0);
}
struct pair { int32 wide; unsigned char byte; };
void narrow(struct pair *p) {
    p->wide = p->byte = 257;
}
```

```click
verifying "members.c";

void clear(struct node* p) {
    owns p->left;
    owns p->right;
    ensures p->left == 0;
    ensures p->right == 0;
}

void narrow(struct pair* p) {
    owns p->wide;
    owns p->byte;
    ensures p->wide == 1;
    ensures p->byte == 1;
}
```

```expect
pass
```
