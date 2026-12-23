int32* id(int32* p) { return p; }
int32 f(int32 n) {
    int32 x = 1;
    int32* a = id(&x);
    int32 i = 0;
    while (i < n) { *a = 7; i++; }
    return x;
}
