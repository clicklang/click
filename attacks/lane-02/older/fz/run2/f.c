int f(long x, int y) {
    if ((unsigned)y < 1u) { if (((int)(((unsigned long)((y & y)) >> 31)) - 100) != (-100)) return 1; return 0; }
    return 1;
}
