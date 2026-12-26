import click::option;

// The outer tag determines whether a slot carries a payload permission.
function occupied<T>(slot: Option<T>) -> Bool {
    match slot {
        Option::None => false,
        Option::Some(value) => true,
    }
}

theorem inserted<T>(x: T) {
    ensures occupied(Option<T>::Some(x)) by {
        reveal(occupied(Option<T>::Some(x)));
        close();
    }
}

theorem outer_full<T>() {
    ensures occupied(Option<Option<T>>::Some(Option<T>::None)) by {
        apply(inserted(Option<T>::None));
        close();
    }
}

// The permission is indexed by type. It carries no assumption about
// representation, storage, or the right to duplicate a payload.
abstract resource payload<T>();

resource slot<A>() {
    field model: Option<A>;
    match model {
        Option::None => {},
        Option::Some(value) => { owns payload<A>(); },
    }
}

contract int32 TakePayload() {
    consumes payload<Option<Integer>>();
    ensures result == 1;
}

contract int32 TakeSlot() {
    consumes s: slot<Option<Integer>>();
    produces after: slot<Option<Integer>>();
    requires s.model == Option<Option<Integer>>::Some(Option<Integer>::None);
    ensures after.model == Option<Option<Integer>>::None;
    ensures result == 1;
}

theorem take(callback: int32 (*)()) executes callback() {
    requires TakePayload(callback);
    ensures TakeSlot(callback) as { s: full, after: cleared } by {
        unfold(full);
        step(TakePayload);
        let cleared = fold(slot<Option<Integer>>(), { model: Option<Option<Integer>>::None });
        close();
    }
}
