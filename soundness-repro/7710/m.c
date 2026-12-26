#include <stdio.h>
#include <stdlib.h>
int f(int*,int*); int main(void){ int*p=malloc(4); *p=0; printf("%d\n", f(p,p)); }
