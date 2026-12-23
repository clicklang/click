int32* fresh_int(void){ int32*p=malloc(4); if(!p)abort(); *p=1; return p; }
int main(void){ int32*s=0; printf("g=%d (claimed 0)\n", g(&s)); }
