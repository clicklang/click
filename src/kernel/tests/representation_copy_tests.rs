use super::*;
use crate::kernel::test_terms::*;

fn heap_pointer(block: &str) -> Address {
    Address::new(AddressBase::from(block), AddressOffset::constant(0))
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/tests/representation_copy_tests.rs");
}
