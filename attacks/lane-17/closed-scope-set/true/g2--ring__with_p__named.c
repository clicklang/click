struct ring { int *data; int head; int tail; int cap; };
void f(struct ring *n, int *q, int *z) {
    n->tail = 0;
    *q = 1;
}
