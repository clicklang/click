pub fn put<T: Copy>(p: &mut Option<T>, y: Option<T>) { *p = y; }
pub fn look<T: Copy>(p: &Option<T>) {}
pub fn mess<T: Copy>(p: &mut Option<T>) {}
pub fn lend<T: Copy>(mut a: Option<T>, y: Option<T>) { put(&mut a, y); look(&a); }
pub fn bad<T: Copy>(mut a: Option<T>, y: Option<T>) { put(&mut a, y); mess(&mut a); look(&a); }
pub fn val<T: Copy>(mut a: Option<T>, y: Option<T>) -> Option<T> { put(&mut a, y); mess(&mut a); a }
