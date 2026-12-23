int main(void){ int a[2]={0,0}, r[2]={0,0}; int*p=a; printf("f=%d (claimed 1)\n", f(&p,r,a+1)); }
