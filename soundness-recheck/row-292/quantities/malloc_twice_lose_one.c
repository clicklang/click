#include <stdlib.h>
void put(int *p) { }
void drop(void) { }
int main1(void) { int *a = malloc(4); if (!a) return 0; int *b = malloc(4); if (!b) { free(a); return 0; } *a = 1; *b = 2; put(a); put(b); drop(); return 1; }
