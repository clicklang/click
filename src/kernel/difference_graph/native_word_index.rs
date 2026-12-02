use crate::kernel::OldMachineTerm;
use crate::kernel::execution_value::storage_keys::{ScalarAtom, ScalarLookupKey};
use crate::persistent::PersistentMap;
use std::hash::{Hash, Hasher};

/// A native probe can miss without preparing a compound storage key. A
/// fingerprint only selects the bucket. The retained key decides equality.
#[derive(Clone, Debug)]
pub(super) struct NativeWordIndex<S: Ord, V> {
    buckets: PersistentMap<(S, u64), Vec<(ScalarLookupKey, V)>>,
}

impl<S: Ord, V> Default for NativeWordIndex<S, V> {
    fn default() -> Self {
        Self {
            buckets: PersistentMap::default(),
        }
    }
}

impl<S: Ord, V: Clone> NativeWordIndex<S, V> {
    pub(super) fn get(&self, scope: S, word: &OldMachineTerm) -> Option<&V> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket = self.buckets.get(&(scope, fingerprint(word)))?;
        Self::find(bucket, &ScalarLookupKey::from_native(word))
    }

    pub(super) fn get_variable(&self, scope: S, variable: crate::kernel::Variable) -> Option<&V> {
        let atom = ScalarAtom::Variable(variable);
        let bucket = self.buckets.get(&(scope, fingerprint(&atom)))?;
        Self::find(bucket, &ScalarLookupKey::Atom(atom))
    }

    fn find<'a>(bucket: &'a [(ScalarLookupKey, V)], key: &ScalarLookupKey) -> Option<&'a V> {
        bucket
            .iter()
            .find_map(|(candidate, value)| (candidate == key).then_some(value))
    }

    pub(super) fn insert(&mut self, scope: S, word: &OldMachineTerm, value: V) {
        let bucket_key = (scope, fingerprint(word));
        let mut bucket = self.buckets.get(&bucket_key).cloned().unwrap_or_default();
        let key = ScalarLookupKey::from_native(word);
        if let Some((_, old)) = bucket.iter_mut().find(|(candidate, _)| candidate == &key) {
            *old = value;
        } else {
            bucket.push((key, value));
        }
        self.buckets.insert(bucket_key, bucket);
    }
}

fn fingerprint(word: &impl Hash) -> u64 {
    let mut hash = crate::id_hash::FingerprintHasher::default();
    word.hash(&mut hash);
    hash.finish()
}

#[cfg(test)]
#[test]
fn typed_and_written_variables_share_one_lookup_in_each_branch() {
    use crate::kernel::{MachineIntegerType, Variable};
    let variable = Variable(9179);
    let word = OldMachineTerm::Variable(variable);
    for [first, second] in [
        [MachineIntegerType::Int32, MachineIntegerType::UInt32],
        [MachineIntegerType::UInt32, MachineIntegerType::Int32],
    ] {
        let mut original = NativeWordIndex::default();
        original.insert(first, &word, 3);
        let mut sibling = original.clone();
        sibling.insert(first, &word, 5);
        sibling.insert(second, &word, 7);
        assert_eq!(original.get_variable(first, variable), Some(&3));
        assert_eq!(original.get(second, &word), None);
        assert_eq!(sibling.get_variable(first, variable), Some(&5));
        assert_eq!(sibling.get_variable(second, variable), Some(&7));
        assert_eq!(sibling.get(second, &word), Some(&7));
    }
}

#[cfg(test)]
#[test]
fn a_fingerprint_match_still_checks_the_written_operand() {
    use crate::kernel::{MachineBinaryOp, MachineIntegerType, Variable};
    let word = |operation| OldMachineTerm::Binary {
        op: operation,
        format: MachineIntegerType::Int32,
        left: Box::new(OldMachineTerm::Variable(Variable(9167))),
        right: Box::new(OldMachineTerm::constant(3)),
    };
    let sum = word(MachineBinaryOp::Add);
    let product = word(MachineBinaryOp::Multiply);
    let mut index = NativeWordIndex::default();
    index.buckets.insert(
        ((), fingerprint(&sum)),
        vec![(ScalarLookupKey::from_native(&product), 13)],
    );
    assert_eq!(index.get((), &sum), None);
    index.insert((), &sum, 17);
    assert_eq!(index.get((), &sum), Some(&17));
    assert_eq!(
        index.buckets.get(&((), fingerprint(&sum))).unwrap().len(),
        2
    );
}
