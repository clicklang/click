int f(unsigned char x, unsigned long y) {
    if (((x % 63) & (long)y) > 2l) { if (!((((x % 63) & (long)y) - 127l) != (-110l))) return 0; return 1; }
    return 1;
}
