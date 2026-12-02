verifying "holder.rs";

// A struct's `Option<Box<Cell>>` field is the box's address, or null for
// `None`. Owning the field holds its value's type resource,
// `Option<Box<box_fields::Cell>>(self.slot)`: the box, when it is `Some`.
impl box_fields::Holder {
    // `self.slot.take()` moves the box out of the field and leaves `None`;
    // the box is freed when the match's binding drops.
    fn read(&mut self) -> u32 {
        owns self.slot;
        ensures old(self.slot) != Option<Box<box_fields::Cell>>::None implies result == old(self.slot.value);
        ensures old(self.slot) == Option<Box<box_fields::Cell>>::None implies result == 0u32;
        ensures self.slot == Option<Box<box_fields::Cell>>::None;
    }

    // Assigning the field drops its old value in place, which the `take`
    // left `None`; the taken box drops at scope end.
    fn put(&mut self, x: u32) {
        owns self.slot;
        ensures self.slot != Option<Box<box_fields::Cell>>::None;
        ensures self.slot.value == x;
    } by {
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        step();
        have load<uint32>(statement(1).region(13).result) == x by close();
        step();
        if at(region(42).entry, _old) != at(region(42).entry, 0) {
            step();
            unfold(Option<Box<box_fields::Cell>>(old(self.slot)));
            unfold(Box<box_fields::Cell>(_old));
            have separate(memory(*_old), memory(self.slot)) by close();
            step();
            have separate(call(2).footprint, memory(self.slot)) by close();
            have self.slot == at(call(2).entry, self.slot) by {
                preserve(memory(self.slot), call(2));
            }
            have separate(call(2).footprint, at(call(2).entry, memory(*self.slot))) by close();
            have load<uint32>(statement(1).region(13).result) == at(call(2).entry, load<uint32>(statement(1).region(13).result)) by {
                preserve(at(call(2).entry, memory(*self.slot)), call(2));
            }
            step();
            step();
            step();
            step();
            have self.slot != 0 by { close(); }
            have self.slot == statement(1).region(13).result by close();
            have load<uint32>(statement(1).region(13).result) == x by close();
            have self.slot.value == x by {
                rewrite(self.slot, statement(1).region(13).result);
                close();
            }
            close(); close(); close(); close();
        } else {
            step();
            step();
            step();
            step();
            step();
            step();
            have self.slot != 0 by { close(); }
            have self.slot.value == x by { close(); }
            close(); close(); close(); close();
        }
    }
}
