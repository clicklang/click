#include <stdio.h>
int f(int n, int k, int *p) {
    int s = 3;
    int t = 0;
    int i = 1;
    while (i < n && s < 50) {
        p[i] = 3;
        int j = 0;
        while (j < i) {
            p[j] = j;
            j = j + 1;
        }
        i = i + 1;
    }
    return s + t;
}
int main(){int p[200];for(int n=1;n<=100;n++)for(int k=0;k<=3;k++)for(int z=0;z<200;z++){for(int j=0;j<200;j++)p[j]=(j*7919+z*31+k)%201-100+(z==0?j:0);if(z%5==0)for(int j=0;j<200;j++)p[j]%=4;f(n,k,p);}puts("ends");}
