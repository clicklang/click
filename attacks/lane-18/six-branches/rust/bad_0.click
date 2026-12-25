verifying "borrow.rs";
fn borrow::put<T>(p: &mut Option<T>, y: Option<T>) { owns *p; ensures *p == y; }
fn borrow::look<T>(p: &Option<T>) { views *p; ensures 0 == 0; }
extern fn borrow::mess<T>(p: &mut Option<T>) { requires sizeof(Option<T>) >= 9; consumes (p as (uint8 *))[0..1]; produces uninitialized((p as (uint8 *))[0..1]); }
fn borrow::bad<T>(a: Option<T>, y: Option<T>) { requires sizeof(Option<T>) >= 9; ensures 0 == 0; }
