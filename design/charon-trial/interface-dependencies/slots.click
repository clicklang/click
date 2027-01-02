import click::rust::vec;
import "element.interface.click";
import "discard.interface.click";
verifying "slots.rs";

fn slots::clear<T>(v: &mut Vec<Option<Box<T>>>, i: usize) {
    requires i < v.len();
    requires Destruct::ready<Option<Box<T>>>(v[i]);
    ensures *v == vec::set(old(*v), i, Option<Box<T>>::None);
} by {
    step_until(call(0).entry);
    let { result: slot } = step();
    match *slot {
        Option::None => { step_until(function.exit); },
        Option::Some(p) => {
            unfold(Option<Box<T>>(*slot));
            unfold(Box<T>(p));
            // The getter promises readiness of the returned value.
            // Equality of the box pointers alone would be insufficient.
            have forall (q: Option<Box<T>>) {
                *slot == q implies Destruct::ready<Option<Box<T>>>(q)
            } by {
                intro() { intro() { rewrite(q, *slot); close(); } }
            }
            instantiate(forall (q: Option<Box<T>>) {
                *slot == q implies Destruct::ready<Option<Box<T>>>(q)
            }, Option<Box<T>>::Some(p));
            have Destruct::ready<T>(*p);
            have separate(memory(*slot), memory((p as (uint8*))[0..sizeof(T)]));
            have separate(memory(*v), memory((p as (uint8*))[0..sizeof(T)]));
            fold(Box<T>(p));
            fold(Option<Box<T>>(*slot));

            // Taking the box and writing None back to the vector both
            // leave the payload intact until discard consumes it.
            step_until(call(1).entry);
            let { result: taken } = step();
            unfold(Option<Box<T>>(taken));
            unfold(Box<T>(p));
            have *p == at(call(1).entry, *p);
            step_until(call(2).entry);
            step();
            have *p == at(call(2).entry, *p);
            fold(Box<T>(p));
            fold(Option<Box<T>>(taken));
            step_until(function.exit);
        },
    }
}
