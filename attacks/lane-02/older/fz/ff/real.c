#include <stdio.h>
int f(void);
static int *held; void put(int *p){*p=2;held=p;} void get(int *p){*p=5;held=0;}
int main(void){printf("%d\n",f());}
