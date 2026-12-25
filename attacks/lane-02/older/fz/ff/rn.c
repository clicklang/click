#include <stdio.h>
#include <stdlib.h>
struct bx { int *p; int v; }; int f(void);
struct bx *mk(int *p){struct bx*b=malloc(sizeof*b);b->p=p;b->v=0;return b;} void set2(int*a){*a=2;} void set5(int*a){*a=5;}
int main(void){printf("%d\n",f());}
