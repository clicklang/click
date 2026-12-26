// Selected by runtime "modeled-pthread". The runtime supplies synchronization,
// storage lifetime and interference. A missing deposit binds the empty assertion.
int pthread_mutex_init(pthread_mutex_t *mutex, const pthread_mutexattr_t *attr) {
    requires attr == 0;
    consumes storage: *mutex;
    consumes state: optional(Resource);
    produces lifetime: mutex_live(mutex);
    ensures result == 0;
}

int pthread_mutex_lock(pthread_mutex_t *mutex) {
    owns access: mutex_use(mutex);
    produces guard: mutex_guard(mutex);
    produces state: type_of(access.payload);
    ensures result == 0;
}

int pthread_mutex_unlock(pthread_mutex_t *mutex) {
    owns access: mutex_use(mutex);
    consumes guard: mutex_guard(mutex);
    consumes state: type_of(access.payload);
    ensures result == 0;
}

int pthread_mutex_destroy(pthread_mutex_t *mutex) {
    consumes lifetime: mutex_live(mutex);
    produces storage: *mutex;
    produces state: optional(type_of(lifetime.payload));
    ensures result == 0;
}

// Only the zero-status branch owns the deferred invocation. Joining
// consumes the right and installs that invocation's checked outputs.
int pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*start_routine)(void *), void *arg) {
    requires attr == 0;
    if result == 0 {
        produces child: completion(*thread, start_routine(arg));
    }
}

int pthread_join(pthread_t thread, void **retval) {
    requires retval == 0;
    consumes child: completion(thread);
    ensures result == 0;
}
