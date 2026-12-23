#[cfg(five)] pub fn f() -> i32 { 5 }
#[cfg(not(five))] pub fn f() -> i32 { 7 }
