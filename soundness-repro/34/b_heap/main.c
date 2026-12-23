/* 1: glibc; one past a legal malloc object cannot equal the next block (chunk header).
   2: with -DPOOL, malloc/free are a header-free size-class pool, as in jemalloc, tcmalloc or musl. */
#ifdef POOL
static _Alignas(16) char pool[4096]; static size_t used;
void *malloc(size_t n){ n=(n+15)&~15ul; if(used+n>sizeof pool) return 0; void*r=pool+used; used+=n; return r; }
void free(void*p){ }
#endif
int main(void){ int *a = malloc(32); a[0]=0; int r=g(a+8); char b[64]; int n=snprintf(b,64,"g(one past a[8])=%d (claimed 0)\n",r); fwrite(b,1,n,stdout); }
