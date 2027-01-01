import click::rust::vec;
verifying "records.rs";

impl<T> Drop for record_drop::Cleanup<T> {
    fn drop(&mut self) {
        requires *self != record_drop::Cleanup<T>::Pending;
        ensures *self == old(*self);
    } by {
        match *self {
            record_drop::Cleanup::Ready(b) => { step_until(function.exit); },
            record_drop::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

impl<T> Destruct for record_drop::Cleanup<T> {
    fn drop_glue(self) {
        requires self != record_drop::Cleanup<T>::Pending;
        requires forall (p: T) { self == record_drop::Cleanup<T>::Ready(p) implies Destruct::ready<T>(p) };
    } by {
        step_until(call(record_drop::Cleanup<T>::drop, 0).entry);
        step();
        match self {
            record_drop::Cleanup::Ready(b) => {
                unfold(record_drop::Cleanup<T>(self));
                have self == record_drop::Cleanup<T>::Ready(b);
                instantiate(forall (p: T) { old(self) == record_drop::Cleanup<T>::Ready(p) implies Destruct::ready<T>(p) }, b);
                have Destruct::ready<T>(b);
                step_until(function.exit);
            },
            record_drop::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

// A record without its own method needs only the two value contracts.
fn record_drop::queue<T>(head: record_drop::Cleanup<T>, tail: record_drop::Payload<T>) {
    consumes record_drop::Cleanup<T>(head);
    requires Destruct::ready<record_drop::Cleanup<T>>(head);
    consumes record_drop::Payload<T>(tail);
    requires Destruct::ready<record_drop::Payload<T>>(tail);
}

// The method checks the state. Its caller keeps the payload resource.
impl<U> Drop for record_drop::Batch<U> {
    fn drop(&mut self) {
        owns *self;
        requires self.state == 0u32;
        ensures self.contents == old(self.contents);
    }
}

// The generated body calls the method and consumes the current payload.
impl<T> Destruct for record_drop::Batch<T> {
    fn drop_glue(&mut self) {
        owns *self;
        consumes record_drop::Payload<T>(self.contents);
        requires self.state == 0u32;
        requires Destruct::ready<record_drop::Payload<T>>(self.contents);
    } by {
        have stored: Destruct::ready<record_drop::Payload<T>>(self.contents);
        step_until(call(record_drop::Batch<T>::drop, 0).entry);
        step();
        match self.contents {
            record_drop::Payload::Empty => {
                unfold(record_drop::Payload<T>(self.contents));
                step_until(function.exit);
            },
            record_drop::Payload::Items(v) => {
                have old(self.contents) == record_drop::Payload<T>::Items(v);
                // Transport readiness through the method's postcondition,
                // then specialize it to the vector in this arm.
                have live: Destruct::ready<record_drop::Payload<T>>(record_drop::Payload<T>::Items(v)) by {
                    intro(i) { intro(p) {
                        instantiate(stored, i, p);
                        close();
                    } }
                }
                have Destruct::ready<Vec<Option<record_drop::Cleanup<T>>>>(v) by {
                    intro(i) { intro() { intro(p) {
                        instantiate(live, i, p);
                        close();
                    } } }
                }
                unfold(record_drop::Payload<T>(self.contents));
                step_until(function.exit);
            },
        }
    }
}

fn record_drop::finish<T>(contents: record_drop::Payload<T>, state: u32) {
    requires state == 0u32;
    consumes record_drop::Payload<T>(contents);
    requires Destruct::ready<record_drop::Payload<T>>(contents);
}

fn record_drop::discard<V>(contents: record_drop::Payload<V>) {
    consumes record_drop::Payload<V>(contents);
    requires Destruct::ready<record_drop::Payload<V>>(contents);
}

fn record_drop::concrete(contents: record_drop::Payload<Box<u32>>) {
    consumes record_drop::Payload<Box<u32>>(contents);
    requires Destruct::ready<record_drop::Payload<Box<u32>>>(contents);
}

impl Drop for record_drop::Drain {
    fn drop(&mut self) {
        owns *self;
        consumes Option<Box<u32>>(self.slot);
        ensures self.slot == Option<Box<u32>>::None;
    } by {
        match self.slot {
            Option::None => {
                unfold(Option<Box<u32>>(self.slot));
                step_until(function.exit);
            },
            Option::Some(b) => {
                unfold(Option<Box<u32>>(self.slot));
                unfold(Box<u32>(b));
                step_until(function.exit);
            },
        }
    }
}

// Reusing the entry value here would drop Some(b) twice.
impl Destruct for record_drop::Drain {
    fn drop_glue(&mut self) {
        owns *self;
        consumes Option<Box<u32>>(self.slot);
    } by {
        step_until(call(record_drop::Drain::drop, 0).entry);
        step();
        have self.slot == Option<Box<u32>>::None;
        step_until(function.exit);
    }
}

fn record_drop::clear(slot: Option<Box<u32>>) {
    consumes Option<Box<u32>>(slot);
}

fn record_drop::boxed(d: Box<record_drop::Drain>) {
    requires aligned(d, alignof(record_drop::Drain));
    consumes Box<record_drop::Drain>(d);
    consumes Option<Box<u32>>(d.slot);
} by {
    unfold(Box<record_drop::Drain>(d));
    step_until(function.exit);
}

impl Drop for record_drop::Log {
    fn drop(&mut self) {
        owns *self;
        ensures self.values == old(self.values);
        ensures self.entries == old(self.entries);
    }
}

impl Destruct for record_drop::Log {
    fn drop_glue(&mut self) {
        owns *self;
        consumes Vec<u32>(self.values);
        consumes Option<Result<u32, VecDeque<u32>>>(self.entries);
    } by {
        step_until(call(record_drop::Log::drop, 0).entry);
        step();
        match self.entries {
            Option::None => {
                unfold(Option<Result<u32, VecDeque<u32>>>(self.entries));
                step_until(function.exit);
            },
            Option::Some(held) => {
                unfold(Option<Result<u32, VecDeque<u32>>>(self.entries));
                match held {
                    Result::Ok(x) => {
                        unfold(Result<u32, VecDeque<u32>>(held));
                        step_until(function.exit);
                    },
                    Result::Err(d) => {
                        unfold(Result<u32, VecDeque<u32>>(held));
                        step_until(function.exit);
                    },
                }
            },
        }
    }
}

fn record_drop::wrapped(values: Vec<u32>, v: Option<Result<u32, VecDeque<u32>>>) {
    consumes Vec<u32>(values);
    consumes Option<Result<u32, VecDeque<u32>>>(v);
}

// The vector discharges the boxes. Archive has no address-taking contract.
fn record_drop::archive(bucket: record_drop::Bucket<u32, Box<u32>>) {
    consumes record_drop::Bucket<u32, Box<u32>>(bucket);
}

impl Destruct for record_drop::Inline {
    fn drop_glue(&mut self) {
        owns *self;
        consumes record_drop::Bucket<Box<u32>, u32>(self.bucket);
    }
}

fn record_drop::inline(bucket: record_drop::Bucket<Box<u32>, u32>) {
    consumes record_drop::Bucket<Box<u32>, u32>(bucket);
}

impl<A: Copy> Drop for record_drop::Guard<A> {
    fn drop(&mut self) {
        owns *self;
        requires self.state == 0u32;
    }
}

fn record_drop::guard<U: Copy>(key: U, state: u32) -> U {
    requires state == 0u32;
    ensures result == key;
}

impl<T> Drop for record_drop::Pair<T> {
    fn drop(&mut self) {
        owns *self;
        owns Box<u32>(self.next);
        ensures self.first == old(self.first);
        ensures self.next == old(self.next);
        ensures *self.next == 0u32;
    }
}

impl<T> Destruct for record_drop::Pair<T> {
    fn drop_glue(&mut self) {
        owns *self;
        consumes record_drop::Cleanup<T>(self.first);
        consumes Box<u32>(self.next);
        requires Destruct::ready<record_drop::Cleanup<T>>(self.first);
    } by {
        step_until(call(record_drop::Pair<T>::drop, 0).entry);
        step();
        unfold(Box<u32>(self.next));
        have *self.next == 0u32;
        step_until(function.exit);
    }
}

fn record_drop::finish_pair<T>(first: record_drop::Cleanup<T>, next: Box<u32>) {
    consumes record_drop::Cleanup<T>(first);
    consumes Box<u32>(next);
    requires Destruct::ready<record_drop::Cleanup<T>>(first);
}
