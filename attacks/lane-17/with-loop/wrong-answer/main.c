#include <stdio.h>
static int *kept;
int f(int*,int);
void put(int*p){kept=p;} int*get(void){*kept=7;return kept;}
int main(void){int a=1;printf("f returned %d\n",f(&a,1));}
