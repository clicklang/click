#include <stdio.h>
static int *saved;
void hide(int *d, int *g){ saved=g; }          /* leaves *g unchanged */
void mut(int *d){ *saved=99; }                 /* owns stash(d): may write what it holds */
void give(int *d, int *g){ saved=0; }          /* leaves *g unchanged */
int z;
int f(void){ int y=10; hide(&z,&y); mut(&z); give(&z,&y); return y; }
int main(void){ printf("%d\n", f()); }
