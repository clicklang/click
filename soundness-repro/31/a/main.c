int main(void){ struct box s; s.data = malloc(4); s.data[0]=1; s.n=0; printf("g=%d (claimed 0)\n", g(&s,s.data)); }
