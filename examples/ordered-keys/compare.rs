pub trait Compare {
    fn cmp(&mut self, a: i32, b: i32) -> i32;

    fn before(&mut self, a: i32, b: i32) -> bool {
        self.cmp(a, b) < 0
    }
}

pub struct Counted {
    pub calls: i32,
}

impl Compare for Counted {
    fn cmp(&mut self, a: i32, b: i32) -> i32 {
        self.calls += 1;
        if a < b { -1 } else if a > b { 1 } else { 0 }
    }
}

pub struct Direct {
    pub seen: i32,
}

impl Compare for Direct {
    fn cmp(&mut self, a: i32, b: i32) -> i32 {
        self.seen += 1;
        if a == b { 0 } else if a < b { -1 } else { 1 }
    }

    fn before(&mut self, a: i32, b: i32) -> bool {
        self.seen += 1;
        a < b
    }
}

fn precedes<C: Compare>(cmp: &mut C, a: i32, b: i32) -> bool {
    cmp.before(a, b)
}

pub fn dynamic(cmp: &mut dyn Compare, pivot: i32, target: i32) -> i32 {
    cmp.cmp(pivot, target)
}

pub fn via_default(a: i32, b: i32) -> bool {
    let mut cmp = Counted { calls: 0 };
    precedes(&mut cmp, a, b)
}

pub fn via_override(a: i32, b: i32) -> bool {
    let mut cmp = Direct { seen: 0 };
    precedes(&mut cmp, a, b)
}

pub fn via_dyn(a: i32, b: i32) -> i32 {
    let mut cmp = Counted { calls: 0 };
    dynamic(&mut cmp, a, b)
}
