import click::rust::vec;

fn slots::element_mut<V>(v: &mut Vec<V>, i: usize) -> &mut V {
    owns *v;
    consumes Vec<V>(*v);
    produces element_loan<Vec<V>, V>(v, i, result, old(*v));
    produces *result;
    produces V(*result);
    requires i < v.len();
    requires Destruct::ready<V>(v[i]);
    ensures *result == old(v[i]);
    ensures Destruct::ready<V>(*result);
}

fn slots::at<W>(j: usize, w: &mut Vec<W>) -> &mut W {
    owns *w;
    consumes Vec<W>(*w);
    produces element_loan<Vec<W>, W>(w, j, result, old(*w));
    produces *result;
    produces W(*result);
    requires j < w.len();
    requires Destruct::ready<W>(w[j]);
    ensures *result == old(w[j]);
    ensures Destruct::ready<W>(*result);
}
