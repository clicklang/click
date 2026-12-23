int32 f(int32 n) {
    int32 x = 1;
    unsigned long a = (unsigned long)&x;
    int32 i = 0;
    while (i < n) { *((int32*)a) = 7; i++; }
    return x;
}
