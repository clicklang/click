verifying "arrays.rs";

impl Drop for Guard {
    fn drop(&mut self) {
        requires separate(memory(*self), memory(self.slot[0..1]));
        owns self.slot;
        owns self.saved;
        owns *self.slot;
        ensures self.slot == old(self.slot);
        ensures self.saved == old(self.saved);
        ensures *self.slot == old(self.saved);
    }
}

fn guarded_array(value: &mut i32, x: u16) -> u32 {
    owns value[0..1];
    ensures result == x;
    ensures value[0] == old(value[0]);
} by {
    step_until(call(Guard_drop, 0).entry);
    have guard.slot == value by { close(); }
    have guard.saved == old(value[0]) by { close(); }
    let before_drop = call(Guard_drop, 0).entry;
    step(Guard_drop);
    have guard.slot == value by { close(); }
    have guard.slot[0] == at(before_drop, guard.saved) by { close(); }
    have value[0] == at(before_drop, guard.saved) by {
        rewrite(value, guard.slot);
        close();
    }
    have value[0] == old(value[0]) by {
        rewrite(value[0], at(before_drop, guard.saved));
        close();
    }
    step_until(function.exit);
    close();
}

fn large_array() -> u8 {
    ensures result == 7;
}

fn increment(value: &mut i32) -> u8 {
    requires value[0] < 2147483647;
    owns value[0..1];
    ensures result == 7;
    ensures value[0] == old(value[0]) + 1;
}

fn empty_array(value: &mut i32) {
    requires value[0] < 2147483647;
    owns value[0..1];
    ensures value[0] == old(value[0]) + 1;
}

fn explicit_array() -> u32 {
    ensures result == 9;
}

fn cast_array(x: u32) -> u8 {
    requires x == 257;
    ensures result == 1;
}
