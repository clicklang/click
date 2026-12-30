# An abstract predicate stays opaque and selects the declared predicate at a concrete type

```click
import click::option;

bound Release<T> {
    predicate allowed(x: T);
    function initial() -> T;
    law can_start() { ensures allowed(initial()); }
}

bound QueueItem<T> extends Release<T> {
    law preserves(x: T, y: T) {
        requires x == y;
        requires Release::allowed(x);
        ensures Release::allowed(y);
    }
}

spec enum Phase { Pending, Done }

predicate completed(x: Phase) { x == Phase::Done }
function start() -> Phase { Phase::Done }

theorem start_done() {
    ensures completed(start()) by {
        reveal(start());
        have start() == Phase::Done;
        reveal(completed(start()));
        close();
    }
}

instance Release<Phase> {
    function initial = start;
    predicate allowed = completed;
    law can_start = start_done;
}

theorem same_phase(x: Phase, y: Phase) {
    requires x == y;
    requires completed(x);
    ensures completed(y);
}

instance QueueItem<Phase> { law preserves = same_phase; }

predicate can_release<T: QueueItem>(x: T) { Release::allowed(x) }

theorem ready_at_start<T: QueueItem>() {
    ensures Release::allowed(Release::initial<T>()) by {
        apply(Release::can_start<T>());
        close();
    }
}

theorem forward<T: QueueItem>(x: T) {
    requires can_release<T>(x);
    ensures Release::allowed<T>(x) by {
        reveal(can_release(x));
        close();
    }
}

theorem inherited<T: QueueItem>(x: T, y: T) {
    requires x == y;
    requires Release::allowed(x);
    ensures Release::allowed(y) by {
        apply(QueueItem::preserves(x, y));
        close();
    }
}

theorem finished(x: Phase) {
    requires can_release<Phase>(x);
    ensures x == Phase::Done by {
        apply(forward<Phase>(x));
        have completed(x);
        reveal(Release::allowed(x));
        close();
    }
}

predicate finished_if_present<T: Release>(item: Option<T>) {
    match item {
        Option::None => true,
        Option::Some(x) => Release::allowed<T>(x),
    }
}

theorem guarded<T: Release>(x: T) {
    requires Release::allowed<T>(x);
    ensures (if Release::allowed(x) { true } else { false }) == true;
}

theorem select_guard(x: Phase) {
    requires completed(x);
    ensures (if Release::allowed(x) { true } else { false }) == true by {
        apply(guarded(x));
        close();
    }
}

theorem some_finished() {
    ensures finished_if_present<Phase>(Option::Some(Phase::Done)) by {
        reveal(finished_if_present<Phase>(Option::Some(Phase::Done)));
        close();
    }
}
```

```expect
pass
```
