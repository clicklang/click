struct ring { int head; int count; int cap; int *slots; };
void push(struct ring *r, int x, int *y) { r->slots[r->head] = x; }
