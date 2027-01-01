// Native Linux test. The wrappers let us exercise both failures and make
// both workers start before either can enter the critical section.
#include <assert.h>
#include <errno.h>
#include <sched.h>
#include "counter.c"

static int fail_at, attempts, joins;
static atomic_int started, ready;

extern int __real_pthread_create(pthread_t *, const pthread_attr_t *,
                                 void *(*)(void *), void *);
extern int __real_pthread_join(pthread_t, void **);

static void *start_together(void *arg) {
    atomic_fetch_add(&started, 1);
    while (!atomic_load(&ready)) sched_yield();
    return increment(arg);
}

int __wrap_pthread_create(pthread_t *handle, const pthread_attr_t *attr,
                          void *(*worker)(void *), void *arg) {
    assert(worker == increment && attr == NULL);
    if (++attempts == fail_at) {
        atomic_store(&ready, 1);
        return EAGAIN;
    }
    int status = __real_pthread_create(handle, attr, start_together, arg);
    assert(status == 0);
    if (attempts == 2) {
        while (atomic_load(&started) != 2) sched_yield();
        atomic_store(&ready, 1);
    }
    return status;
}

int __wrap_pthread_join(pthread_t handle, void **value) {
    assert(attempts == 2 && joins < 2 && value == NULL);
    ++joins;
    int status = __real_pthread_join(handle, value);
    assert(status == 0);
    return status;
}

int main(void) {
    struct counter counter = { .flag = 0, .value = 42 };
    for (fail_at = 0; fail_at <= 2; ++fail_at) {
        int expected = fail_at ? fail_at - 1 : 2;
        for (int i = 0; i < (fail_at ? 50 : 2000); ++i) {
            attempts = joins = 0;
            atomic_store(&started, 0);
            atomic_store(&ready, 0);
            int ok = increment_twice(&counter);
            assert(ok == !fail_at);
            assert(joins == expected && atomic_load(&started) == expected);
            assert(atomic_load(&counter.flag) == 1);
            assert(counter.value == (unsigned)expected);
        }
    }
    return 0;
}
