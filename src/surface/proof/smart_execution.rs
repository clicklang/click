//! Smart execution search, fact transport, and theorem selection.

use super::proof_object::StepUntilTarget;
use super::*;

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/proof/smart_execution.rs");
}

// Discovery methods are deliberately not methods of Proof.

// Source spelling adapters for the kernel ProofSearch interface.
mod history_equalities;
pub(super) use history_equalities::{CitedResource, FootprintProof};
mod search;
pub(super) use search::{TransportSource, execute_until};

#[path = "driver/theorems.rs"]
mod driver;
