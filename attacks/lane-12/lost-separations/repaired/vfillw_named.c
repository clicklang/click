struct vec { int *data; int len; int cap; };
void vfill(struct vec *v, int n, int *log) {
    int i = 0;
    while (i < n) {
        v->data[i] = 0;
        *log = i;
        i = i + 1;
    }
}
