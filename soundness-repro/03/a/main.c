int main(void){ printf("g(0)=%d (claimed 1)\n", g(0)); fflush(stdout); volatile int z=0; printf("f(0)=%d\n", f(z)); }
