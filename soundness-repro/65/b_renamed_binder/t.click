resource z(p: int32*) { owns p[0..1]; fact forall (j: int32) { 0 <= j and j < 1 implies (forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 }) }; }
