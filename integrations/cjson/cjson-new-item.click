verifying "cJSON.c";

contract void* Allocate(uint64 size) {
    requires size == sizeof(struct cJSON);
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8*))[0u64..size]);
    }
}

cJSON* cJSON_New_Item(const internal_hooks* const hooks) {
    views hooks->allocate;
    requires Allocate(hooks->allocate);
    if result != 0 {
        allocates(result, sizeof(struct cJSON));
        // Transfer the storage and state its initialization byte by byte below.
        produces uninitialized((result as (uint8*))[0u64..sizeof(struct cJSON)]);
    }
    ensures result != 0 implies (0u64..sizeof(struct cJSON)).all(|k| {
        defined((result as (uint8*))[k]) and (result as (uint8*))[k] == 0u8
    });
} by {
    step();
    step(Allocate);
    step();
    if program::node != 0 {
        step_until(function.exit);
        have (0u64..sizeof(struct cJSON)).all(|k| {
            defined((result as (uint8*))[k]) and (result as (uint8*))[k] == 0u8
        }) by {
            intro() {
                instantiate(at(statement(1).statement(0).exit,
                    (0u64..sizeof(struct cJSON)).all(|j| {
                        defined((program::node as (uint8*))[j]) and
                        (program::node as (uint8*))[j] == 0u8
                    })), k);
                // Returning retires the local variable, preserving the allocated bytes.
                have at(statement(1).statement(0).exit,
                    defined((program::node as (uint8*))[k])) by { close(); }
                have separate(statement(2).footprint, memory((result as (uint8*))[k])) by { close(); }
                have defined((result as (uint8*))[k]) by { close(); }
                have (result as (uint8*))[k] == 0u8 by { close(); }
                close();
            }
        }
    } else {
        step_until(function.exit);
    }
}
