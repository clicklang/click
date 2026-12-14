import "legacy.interface.click";
import "modern.interface.click";
verifying "src/lib.rs";

fn search::find(data: &[u8]) -> Option<usize> {
    requires data.len() == 0u64;
    ensures result == Option<usize>::None;
}
