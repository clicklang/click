#include <stdio.h>
static _Alignas(16) unsigned char pool[4096]; static unsigned long at = 8;
void *take(unsigned long n) { void *p = pool + at; at += (n + 7) & ~7ul; return p; }
void give(void *p) { (void)p; }
int f(void); int main(void) { printf("%d\n", f()); }
