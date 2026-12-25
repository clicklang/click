verifying "borrow.rs";
fn borrow::put<T>(p: &mut Option<T>, y: Option<T>) { owns *p; ensures *p == y; }
fn borrow::look<T>(p: &Option<T>) { views *p; ensures 0 == 0; }
extern fn borrow::mess<T>(p: &mut Option<T>) { consumes *p; produces uninitialized(*p); }
fn borrow::val<T>(a: Option<T>, y: Option<T>) -> Option<T> { requires sizeof(Option<T>) >= 9; ensures 0 == 0; }
