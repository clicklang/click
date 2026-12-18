//! Finite constructors are the least fixed point of the declaration graph.
//! Each satisfied field discharges exactly one dependency of its constructor.
//! A datatype enters the queue once, when its first constructor is ready.

pub(super) struct FiniteConstructors {
    waiting: Vec<Vec<usize>>,
    remaining: Vec<(usize, usize)>,
    ready: Vec<bool>,
    pending: Vec<usize>,
}

impl FiniteConstructors {
    pub(super) fn new(count: usize) -> Self {
        Self {
            waiting: vec![vec![]; count],
            remaining: vec![],
            ready: vec![false; count],
            pending: vec![],
        }
    }

    /// Only direct fields are needed for a finite witness. For example,
    /// Nil witnesses List<T> independently of T.
    pub(super) fn constructor(&mut self, owner: usize, fields: impl IntoIterator<Item = usize>) {
        let index = self.remaining.len();
        let mut count = 0;
        for field in fields {
            self.waiting[field].push(index);
            count += 1;
        }
        crate::instrumentation::record_deterministic_work(1 + count);
        if count == 0 {
            self.mark(owner);
        } else {
            self.remaining.push((owner, count));
        }
    }

    fn mark(&mut self, owner: usize) {
        if !self.ready[owner] {
            self.ready[owner] = true;
            self.pending.push(owner);
        }
    }

    pub(super) fn finish(mut self) -> Vec<bool> {
        while let Some(grounded) = self.pending.pop() {
            let waiting = std::mem::take(&mut self.waiting[grounded]);
            crate::instrumentation::record_deterministic_work(1 + waiting.len());
            for index in waiting {
                let (owner, count) = &mut self.remaining[index];
                *count -= 1;
                if *count == 0 {
                    let owner = *owner;
                    self.mark(owner);
                }
            }
        }
        self.ready
    }
}
