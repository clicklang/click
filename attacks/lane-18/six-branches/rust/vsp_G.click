verifying "borrow.rs";
fn borrow::put<T>(p: &mut Option<T>, y: Option<T>) { owns *p; ensures *p == y; }
fn borrow::look<T>(p: &Option<T>) { views *p; ensures 0 == 0; }
extern fn borrow::mess<T>(p: &mut Option<T>) { requires sizeof(Option<T>) >= 9; consumes uninitialized((p as (uint8 *))[0..sizeof(Option<T>)]); produces uninitialized((p as (uint8 *))[0..8]); produces (p as (uint8 *))[8..sizeof(Option<T>)]; }
fn borrow::val<T>(a: Option<T>, y: Option<T>) -> Option<T> { requires sizeof(Option<T>) >= 9; ensures sizeof(Option<T>) >= 9; }
