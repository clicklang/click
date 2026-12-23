int main(){ alignas(64) int a[8] = {0}; printf("claim: stores 1\n"); fflush(stdout); void (*volatile h)(int*) noexcept = f; h(a+1); printf("got %d\n", a[1]); }
