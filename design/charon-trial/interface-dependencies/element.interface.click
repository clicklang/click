import click::rust::vec;

fn slots::element_mut<V>(v: &mut Vec<V>, i: usize) -> &mut V {
    loan result from Vec::index_mut(v, i);
    requires i < v.len();
    requires Destruct::ready<V>(v[i]);
    ensures *result == old(v[i]);
    ensures Destruct::ready<V>(*result);
}

fn slots::at<W>(j: usize, w: &mut Vec<W>) -> &mut W {
    loan result from Vec::index_mut(w, j);
    requires j < w.len();
    requires Destruct::ready<W>(w[j]);
    ensures *result == old(w[j]);
    ensures Destruct::ready<W>(*result);
}
