//! Report-local disambiguation; never retained by checking or error capture.
use super::*;
use crate::kernel::MemoryRange;

const MAX_RANGES: usize = 64;

#[derive(Clone, Default)]
pub(super) struct RangeCollisions {
    entries: Vec<(String, MemoryRange, Option<usize>)>,
    collecting: bool,
    limited: bool,
}

impl RangeCollisions {
    pub(super) fn observe(&mut self, text: &str, range: &MemoryRange) -> Option<String> {
        if let Some((_, _, label)) = self
            .entries
            .iter()
            .find(|(spelling, value, _)| spelling == text && value == range)
        {
            return label.map(|id| format!(" [range {}]", alphabetic_label(id)));
        }
        if self.collecting {
            if self.entries.len() < MAX_RANGES {
                self.entries.push((text.to_owned(), range.clone(), None));
            } else {
                self.limited = true;
            }
        }
        None
    }

    fn finish(&mut self) -> bool {
        self.collecting = false;
        let mut next = 0;
        for index in 0..self.entries.len() {
            if self.entries.iter().enumerate().any(|(other, entry)| {
                other != index
                    && entry.0 == self.entries[index].0
                    && entry.1.base() == self.entries[index].1.base()
                    && entry.1.retained_bounds() == self.entries[index].1.retained_bounds()
                    && entry.1.element_width() == self.entries[index].1.element_width()
                    && entry.1.kind() == self.entries[index].1.kind()
            }) {
                self.entries[index].2 = Some(next);
                next += 1;
            }
        }
        next != 0
    }
}

impl MemoryStateLabels {
    pub(crate) fn begin_range_collision_detection(&mut self) {
        self.range_collisions = Some(RangeCollisions {
            collecting: true,
            ..Default::default()
        });
    }

    pub(crate) fn finish_range_collision_detection(&mut self) -> bool {
        self.range_collisions
            .as_mut()
            .is_some_and(RangeCollisions::finish)
    }

    pub(crate) fn end_range_collision_detection(&mut self) {
        self.range_collisions = None;
    }

    fn range_object_identity(&mut self, pointer: &Address) -> String {
        if let Some((parameters, arguments)) = self.naming.as_deref() {
            for (parameter, argument) in parameters.iter().zip(arguments).take(128) {
                if let Some(value) = argument.pointer_literal()
                    && value.provenance() == pointer
                {
                    return format!("parameter `{}`", parameter.name());
                }
            }
        }
        self.legend_pointer(pointer)
    }

    pub(crate) fn range_collision_legend(&mut self) -> String {
        let Some(collisions) = self.range_collisions.clone() else {
            return String::new();
        };
        let mut result = String::new();
        for (_, range, label) in collisions.entries {
            let Some(label) = label else { continue };
            if result.is_empty() {
                result.push_str(
                    "\n  range identities (same printed footprint, different internal identities):",
                );
            }
            let (provenance, opaque, known) = range.diagnostic_pointer_metadata();
            let provenance = self.range_object_identity(provenance);
            let bounds = match (known, opaque) {
                (true, None) => "known object bounds".to_owned(),
                (true, Some(origin)) => format!(
                    "known bounds; retained bounds identity = {}",
                    self.range_object_identity(origin)
                ),
                (false, Some(origin)) => {
                    format!("opaque bounds from {}", self.range_object_identity(origin))
                }
                (false, None) => "unknown bounds".to_owned(),
            };
            // Keep the legend bounded even for large symbolic pointer terms.
            let bounded = |text: String| {
                let prefix = text.chars().take(400).collect::<String>();
                if prefix.len() < text.len() {
                    format!("{prefix}…")
                } else {
                    prefix
                }
            };
            result.push_str(&format!(
                "\n    range {}: object identity = {}; bounds = {}",
                alphabetic_label(label),
                bounded(provenance),
                bounded(bounds)
            ));
        }
        if collisions.limited {
            result.push_str("\n  range identity comparison limited to the first 64 distinct displayed representations");
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{AddressBase, Pointer, ProgramType};

    fn range(origin: u64) -> MemoryRange {
        let base = Address::symbolic(Variable(987_800));
        let value = Pointer::new(
            Address::symbolic(Variable(origin)),
            ProgramType::Int32Pointer,
        )
        .with_address(base);
        MemoryRange::from_pointer_value(
            &value,
            crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(0)),
            crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(1)),
            4,
        )
    }

    #[test]
    fn range_collision_reports_keep_the_written_conditional_bound_cold() {
        use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport};

        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(1_099_856));
        let end = KernelTerm::machine_if_shared(
            MachineIntegerType::Int32,
            [
                KernelTerm::boolean_literal(true),
                KernelTerm::int32_literal(2),
                KernelTerm::int32_literal(3),
            ],
        );
        let facts = [1_099_857, 1_099_858].map(|origin| {
            let pointer = Pointer::new(
                Address::symbolic(Variable(origin)),
                ProgramType::Int32Pointer,
            )
            .with_address(base.clone());
            ResourceFact::view_memory(
                MemoryRange::from_retained_bounds(
                    &pointer,
                    ExecutionValue::Shared(KernelTerm::int32_literal(0)),
                    ExecutionValue::Shared(end.clone()),
                    4,
                )
                .unwrap(),
            )
        });
        let exports = KernelTermExport::machine_export_count();
        let mut labels = MemoryStateLabels::default();
        labels.begin_range_collision_detection();
        let [first, second] = facts
            .each_ref()
            .map(|fact| render_resource_fact_labeled(fact, &mut labels));
        assert_eq!(first, second);
        assert!(first.contains("0..if(true, 2, 3)"), "{first}");
        assert!(labels.finish_range_collision_detection());
        for (fact, label) in facts.iter().zip(["[range A]", "[range B]"]) {
            let text = render_resource_fact_labeled(fact, &mut labels);
            assert!(text.contains(label), "{text}");
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!end.has_cached_native_argument());
    }

    #[test]
    fn equal_ranges_and_different_spellings_do_not_get_labels() {
        let mut collisions = RangeCollisions {
            collecting: true,
            ..Default::default()
        };
        let one = range(987_801);
        collisions.observe("memory(p)", &one);
        collisions.observe("memory(p)", &one.clone());
        collisions.observe("memory(q)", &range(987_802));
        assert!(!collisions.finish());
        assert_eq!(collisions.entries.len(), 2);
        assert_eq!(collisions.observe("memory(p)", &one), None);
    }

    #[test]
    fn collision_labels_are_shared_and_collection_is_capped() {
        let mut labels = MemoryStateLabels::default();
        assert!(labels.range_collisions.is_none());
        labels.begin_range_collision_detection();
        for index in 0..100 {
            labels
                .range_collisions
                .as_mut()
                .unwrap()
                .observe("memory(p)", &range(987_801 + index));
        }
        assert_eq!(
            labels.range_collisions.as_ref().unwrap().entries.len(),
            MAX_RANGES
        );
        assert!(labels.finish_range_collision_detection());
        let collisions = labels.range_collisions.as_mut().unwrap();
        assert_eq!(
            collisions.observe("memory(p)", &range(987_801)),
            Some(" [range A]".into())
        );
        assert_eq!(
            collisions.observe("memory(p)", &range(987_802)),
            Some(" [range B]".into())
        );
        assert!(
            labels
                .range_collision_legend()
                .contains("limited to the first 64")
        );
        labels.end_range_collision_detection();
        assert!(labels.range_collisions.is_none());
    }

    #[test]
    fn ordinary_rendering_does_not_collect_collisions() {
        let mut labels = MemoryStateLabels::default();
        for origin in 987_801..987_805 {
            let fact = ResourceFact::View(Resource::Memory(range(origin)));
            let text = render_resource_fact_labeled(&fact, &mut labels);
            assert!(!text.contains("[range "));
            assert!(labels.range_collisions.is_none());
        }
        // Keep a concrete object in the metadata coverage too.
        let value = Pointer::new(
            Address::new(
                AddressBase::Concrete("global:table".into()),
                AddressOffset::constant(0),
            ),
            ProgramType::Int32Pointer,
        );
        let range = MemoryRange::from_pointer_value(
            &value,
            crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(0)),
            crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(1)),
            4,
        );
        assert!(range.diagnostic_pointer_metadata().2);
    }
}
