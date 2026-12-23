void drop_cell(int32* p);
int32 f(int32* p) {
    int32 i = 0;
    int32 s = 0;
    while (i < 2) { s = *p; drop_cell(p); p = 0; i = i + 1; }
    return 0;
}
