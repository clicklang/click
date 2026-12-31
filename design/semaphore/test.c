// Native C11 checks, separate from the Click proof.
#ifdef NDEBUG
#error "Run the semaphore checks with assertions enabled"
#endif
#include "count.c"
#include <assert.h>
#include <threads.h>

enum { capacity = 3, workers = 8, rounds = 10000 };
static atomic_int semaphore;
static atomic_int active;

static int worker(void *unused) {
    (void)unused;
    for (int i = 0; i < rounds; ++i) {
        count_wait(&semaphore);
        int before = atomic_fetch_add(&active, 1);
        assert(before >= 0 && before < capacity);
        if (i % 32 == 0) thrd_yield();
        assert(atomic_fetch_sub(&active, 1) > 0);
        count_post(&semaphore);
    }
    return 0;
}

int main(void) {
    atomic_int empty = 0;
    count_init(&empty, 0);
    assert(!count_try_wait(&empty));
    assert(count_try_post(&empty));
    assert(count_try_wait(&empty));
    assert(!count_try_wait(&empty));

    atomic_int full = 0;
    count_init(&full, INT_MAX - 1);
    assert(!count_try_post(&full));
    assert(count_try_wait(&full));
    assert(count_try_post(&full));
    assert(!count_try_post(&full));

    count_init(&semaphore, capacity);
    count_round_trip_two(&semaphore);
    for (int i = 0; i < capacity; ++i) assert(count_try_wait(&semaphore));
    assert(!count_try_wait(&semaphore));
    for (int i = 0; i < capacity; ++i) assert(count_try_post(&semaphore));

    thrd_t threads[workers];
    for (int i = 0; i < workers; ++i)
        assert(thrd_create(&threads[i], worker, NULL) == thrd_success);
    for (int i = 0; i < workers; ++i)
        assert(thrd_join(threads[i], NULL) == thrd_success);
    assert(atomic_load(&active) == 0);
    for (int i = 0; i < capacity; ++i) assert(count_try_wait(&semaphore));
    assert(!count_try_wait(&semaphore));
}
