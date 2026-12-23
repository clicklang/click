int main(void){ unsigned char b[1]={0}; volatile unsigned long n=0; printf("f=%d (claimed 1)\n", f(0,b,n)); }
