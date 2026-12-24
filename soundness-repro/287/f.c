#include <stdint.h>
int f(void) {
#ifdef INT32_MAX
    return 1;
#else
    return 2;
#endif
}
