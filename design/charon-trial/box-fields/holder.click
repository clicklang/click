verifying "holder.rs";

// Owning the field holds its current value's type resource. Only
// the Some variant owns a box.
impl box_fields::Holder {
    // `self.slot.take()` moves the box out of the field and leaves `None`;
    // the box is freed when the match's binding drops.
    fn read(&mut self) -> u32 {
        owns self.slot;
        ensures result == old(match self.slot { Option::Some(b) => b.value, Option::None => 0u32 });
        ensures self.slot == Option<Box<box_fields::Cell>>::None;
    } by {
        match self.slot {
            Option::None => {
                unfold(Option<Box<box_fields::Cell>>(self.slot));
                step_until(function.exit);
            },
            Option::Some(ptr) => {
                unfold(Option<Box<box_fields::Cell>>(self.slot));
                unfold(Box<box_fields::Cell>(ptr));
                step_until(function.exit);
            },
        }
    }

    // Assigning the field drops its old value in place, which the `take`
    // left `None`; the taken box drops at scope end.
    fn put(&mut self, x: u32) {
        owns self.slot;
        ensures self.slot != Option<Box<box_fields::Cell>>::None;
        ensures (match self.slot { Option::Some(b) => b.value, Option::None => 0u32 }) == x;
    } by {
        match self.slot {
            Option::None => {
                unfold(Option<Box<box_fields::Cell>>(self.slot));
                step_until(function.exit);
            },
            Option::Some(ptr) => {
                unfold(Option<Box<box_fields::Cell>>(self.slot));
                unfold(Box<box_fields::Cell>(ptr));
                step_until(function.exit);
            },
        }
    }
}
