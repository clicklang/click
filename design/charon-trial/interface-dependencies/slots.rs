pub fn discard<U>(x: U) {
    drop(x);
}

pub fn element_mut<V>(v: &mut Vec<V>, i: usize) -> &mut V {
    at(i, v)
}

fn at<W>(j: usize, w: &mut Vec<W>) -> &mut W {
    &mut w[j]
}

pub fn clear<T>(v: &mut Vec<Option<Box<T>>>, i: usize) {
    discard(element_mut(v, i).take());
}
