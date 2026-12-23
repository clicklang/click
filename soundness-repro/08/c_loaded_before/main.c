int main(void){ int32 a[2]; struct box s; a[0] = 1; s.data = a + 2; s.n = 0; printf("f=%d (claimed 0)\n", f(&s)); }
