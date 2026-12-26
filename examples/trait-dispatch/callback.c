int replace(int* p, int x) {
    int previous = *p;
    *p = x;
    return previous;
}

int dispatch(int (*method)(int*, int), int* p, int x) {
    return method(p, x);
}

int exchange(int* p, int x) {
    return dispatch(replace, p, x);
}

unsigned int reset(unsigned int (*method)(unsigned int*, unsigned int),
                   unsigned int* p, unsigned int x) {
    return method(p, x);
}
