resource service(owner: struct service*) {
    owns *owner;
    owns owner->cell[0..1];
    fact 0 <= owner->phase;
    fact owner->phase <= 1;
    fact owner->cell[0] == owner->phase;
    fact separate(memory(*owner), memory(owner->cell[0..1]));
}

verifying "service_init.c";
verifying "service_step.c";
verifying "service_run.c";

int32 service_init(struct service* owner, int32 cell[]) {
    consumes *owner;
    consumes cell[0..1];
    produces service(owner);

    ensures result == 0;
    ensures owner->phase == 0;
    ensures owner->cell == cell;
    ensures owner->cell[0] == 0;
} by {
    step_until(function.exit);
    have owner->cell == cell;
    have owner->phase == 0;
    have cell[0] == 0;
    have owner->cell[0] == owner->phase by {
        rewrite(owner->cell, cell);
        rewrite(owner->phase, 0);
        close();
    }
    fold(service(owner));
    close();
}

int32 service_step(struct service* owner) {
    owns service(owner);

    ensures result == owner->phase;
    ensures owner->cell == old(owner->cell);
    ensures 0 <= owner->phase;
    ensures owner->phase <= 1;
    ensures owner->cell[0] == owner->phase;
} by {
    unfold(service(owner));
    branch ensuring {
        fact 0 <= owner->phase;
        fact owner->phase <= 1;
        fact owner->cell == old(owner->cell);
        fact separate(memory(*owner), memory(owner->cell[0..1]));
        owns *owner;
        owns owner->cell[0..1];
    } {
        true => {
            step();
            have owner->cell == old(owner->cell);
        }
        false => {
            step();
            have owner->cell == old(owner->cell);
        }
    }
    step();
    have separate(memory(owner->cell[0]), memory(owner->phase)) by close();
    have separate(region(3).footprint, memory(owner->phase)) by close();
    fold(service(owner));
    observe(service(owner));
    step();
    close();
}

int32 service_run(struct service* owner) diverges {
    owns service(owner);
} by {
    step();
    loop diverges {
        invariant 0 <= owner->phase;
        invariant owner->phase <= 1;
        initialize by close();
        maintain by {
            step();
        }
    }
    close();
}
