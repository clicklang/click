int f(int x) {
    if ((unsigned long)x != 2ul) { if ((int)((unsigned long)x) < 3) { if (!((int)x != 1)) return 0; return 1; } }
    return 1;
}
