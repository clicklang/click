//! Structural floating-point predicates. Comparison and classification are
//! distinct operations: neither import nor a shape read evaluates IEEE values.
use super::*;

impl KernelFloatType {
    pub(in crate::kernel::primitives) fn exponent_and_fraction_widths(self) -> (u32, u32) {
        match self {
            Self::Float32 => (8, 23),
            Self::Float64 => (11, 52),
        }
    }

    /// Evaluate closed scalar inputs at their written width and otherwise retain
    /// the exact operand producers in a Boolean root.
    #[cfg(test)]
    pub(crate) fn comparison(
        self,
        left: OldMachineTerm,
        right: OldMachineTerm,
        operator: ComparisonOperator,
    ) -> StoredConditionTerm {
        let root = FloatOperandView::Native(self, &left)
            .program_comparison(operator, FloatOperandView::Native(self, &right))
            .expect("both comparison operands have the selected format");
        StoredConditionTerm::from_root(root).expect("float comparison is Boolean")
    }

    #[cfg(test)]
    pub(crate) fn classification(
        self,
        value: OldMachineTerm,
        classification: FloatClassification,
    ) -> StoredConditionTerm {
        let root = FloatOperandView::Native(self, &value).evaluated_classification(classification);
        StoredConditionTerm::from_root(root).expect("float classification is Boolean")
    }

    pub(crate) fn classify_bits(self, bits: u64, classification: FloatClassification) -> bool {
        let (exponent_bits, fraction_bits) = self.exponent_and_fraction_widths();
        let exponent_mask = (1u64 << exponent_bits) - 1;
        let exponent = (bits >> fraction_bits) & exponent_mask;
        let fraction = bits & ((1u64 << fraction_bits) - 1);
        let all_ones = exponent == exponent_mask;
        let zero_exponent = exponent == 0;
        match classification {
            FloatClassification::Finite => !all_ones,
            FloatClassification::Infinite => all_ones && fraction == 0,
            FloatClassification::Zero => zero_exponent && fraction == 0,
            FloatClassification::Subnormal => zero_exponent && fraction != 0,
            FloatClassification::Nan => all_ones && fraction != 0,
        }
    }

    pub(crate) fn compare_bits(self, left: u64, right: u64, operator: ComparisonOperator) -> bool {
        let nan = FloatClassification::Nan;
        let left_nan = self.classify_bits(left, nan);
        let right_nan = self.classify_bits(right, nan);
        if left_nan || right_nan {
            return matches!(operator, ComparisonOperator::NotEqual);
        }

        let left_zero = self.classify_bits(left, FloatClassification::Zero);
        let right_zero = self.classify_bits(right, FloatClassification::Zero);
        let equal = (left_zero && right_zero) || left == right;
        if equal {
            return matches!(
                operator,
                ComparisonOperator::Equal
                    | ComparisonOperator::LessEqual
                    | ComparisonOperator::GreaterEqual
            );
        }

        // Order the two payloads by the usual monotone key: complement a negative
        // encoding, set the sign bit of a non-negative one. The complement has to
        // stay inside the format's own width, since these payloads sit in a `u64`
        // that is wider than every format except binary64. Complementing all 64
        // bits of a binary32 payload would raise every negative value above every
        // non-negative one, making `-1.0f < 1.0f` false.
        let (exponent_bits, fraction_bits) = self.exponent_and_fraction_widths();
        let width = exponent_bits + fraction_bits + 1;
        let payload_mask = if width >= u64::BITS {
            u64::MAX
        } else {
            (1u64 << width) - 1
        };
        let sign_bit = 1u64 << (exponent_bits + fraction_bits);
        let ordering_key = |bits: u64| {
            if bits & sign_bit != 0 {
                !bits & payload_mask
            } else {
                bits ^ sign_bit
            }
        };
        let left_key = ordering_key(left);
        let right_key = ordering_key(right);
        match operator {
            ComparisonOperator::Equal => false,
            ComparisonOperator::NotEqual => true,
            ComparisonOperator::LessThan => left_key < right_key,
            ComparisonOperator::LessEqual => left_key <= right_key,
            ComparisonOperator::GreaterThan => left_key > right_key,
            ComparisonOperator::GreaterEqual => left_key >= right_key,
        }
    }
}

impl KernelTerm {
    /// Keep written scalar syntax and operand order in the condition index.
    pub(in crate::kernel) fn value_predicate_key(&self) -> Option<AtomicConditionKey> {
        match self.node() {
            KernelTermNode::AlgebraicEqual { arguments } => {
                Some(AtomicConditionKey::AlgebraicEquality(
                    arguments
                        .each_ref()
                        .map(crate::kernel::execution_value::storage_keys::algebraic_for_root),
                ))
            }
            KernelTermNode::FloatIdentity { .. }
            | KernelTermNode::FloatCompare { .. }
            | KernelTermNode::FloatClassify { .. } => {
                let (format, predicate) = self
                    .read_float_condition(|root| Ok(root.scalar_storage_key()))
                    .ok()?;
                Some(AtomicConditionKey::FloatPredicate(format, predicate))
            }
            _ => None,
        }
    }

    fn read_float_condition<'a, T>(
        &'a self,
        mut read: impl FnMut(&'a KernelTerm) -> Result<T, &'static str>,
    ) -> Result<(KernelFloatType, FloatCondition<T>), &'static str> {
        Ok(match self.node() {
            KernelTermNode::FloatIdentity {
                format,
                arguments: [left, right],
            } => (
                *format,
                FloatCondition::Identity {
                    left: read(left)?,
                    right: read(right)?,
                },
            ),
            KernelTermNode::FloatCompare {
                format,
                operator,
                arguments: [left, right],
            } => (
                *format,
                FloatCondition::Comparison {
                    operator: *operator,
                    left: read(left)?,
                    right: read(right)?,
                },
            ),
            KernelTermNode::FloatClassify {
                format,
                classification,
                operand,
            } => (
                *format,
                FloatCondition::Classification {
                    classification: *classification,
                    value: read(operand)?,
                },
            ),
            _ => return Err("expected float predicate"),
        })
    }

    pub(crate) fn float_identity(
        format: KernelFloatType,
        arguments: [Self; 2],
    ) -> Result<Self, &'static str> {
        if arguments
            .iter()
            .any(|arg| arg.ty() != &KernelType::Program(format.program_type()))
        {
            return Err("float identity operand type");
        }
        Ok(Self::intern(
            KernelType::Bool,
            KernelTermNode::FloatIdentity { format, arguments },
        ))
    }

    pub(in crate::kernel) fn mirrored_float_identity(&self) -> Option<Self> {
        let KernelTermNode::FloatIdentity {
            format,
            arguments: [left, right],
        } = self.node()
        else {
            return None;
        };
        Self::float_identity(*format, [right.clone(), left.clone()]).ok()
    }

    pub(crate) fn float_compare(
        format: KernelFloatType,
        operator: ComparisonOperator,
        arguments: [Self; 2],
    ) -> Result<Self, &'static str> {
        if arguments
            .iter()
            .any(|arg| arg.ty() != &KernelType::Program(format.program_type()))
        {
            return Err("float comparison operand type");
        }
        Ok(Self::intern(
            KernelType::Bool,
            KernelTermNode::FloatCompare {
                format,
                operator,
                arguments,
            },
        ))
    }

    pub(crate) fn float_classify(
        format: KernelFloatType,
        classification: FloatClassification,
        operand: Self,
    ) -> Result<Self, &'static str> {
        if operand.ty() != &KernelType::Program(format.program_type()) {
            return Err("float classification operand type");
        }
        Ok(Self::intern(
            KernelType::Bool,
            KernelTermNode::FloatClassify {
                format,
                classification,
                operand,
            },
        ))
    }
}

#[cfg(test)]
impl KernelTermImport {
    pub(in crate::kernel::primitives::kernel_term) fn float_condition(
        &mut self,
        format: KernelFloatType,
        value: &FloatCondition,
    ) -> KernelTerm {
        match value {
            FloatCondition::Identity { left, right } => KernelTerm::float_identity(
                format,
                [self.float(format, left), self.float(format, right)],
            ),
            FloatCondition::Comparison {
                operator,
                left,
                right,
            } => KernelTerm::float_compare(
                format,
                *operator,
                [self.float(format, left), self.float(format, right)],
            ),
            FloatCondition::Classification {
                classification,
                value,
            } => KernelTerm::float_classify(format, *classification, self.float(format, value)),
        }
        .expect("imported float predicate operands")
    }
}

#[cfg(test)]
impl KernelFloatType {
    pub(crate) fn written_predicate(self, predicate: &FloatCondition) -> StoredConditionTerm {
        let root = KernelTermImport::for_exact_field_inputs().float_condition(self, predicate);
        StoredConditionTerm::from_root(root).expect("float predicate")
    }
}

#[cfg(test)]
impl StoredConditionTerm {
    pub(crate) fn export_float_predicate(&self) -> Self {
        let root = self.root().expect("stored float predicate");
        for operand in root.children() {
            FloatOperandView::Shared(operand)
                .written_operand()
                .expect("exported float operand");
        }
        KernelTermExport::stored_condition(root).expect("stored float predicate")
    }
}

impl FloatOperandView<'_> {
    /// The native evaluator can select a constant arm of an If. Shared
    /// roots fold only closed arithmetic.
    fn evaluated_bits(self) -> Option<u64> {
        match self {
            Self::Native(..) => self.constant_bits(),
            Self::Shared(_) => self.closed_arithmetic_bits(),
        }
    }

    pub(crate) fn evaluated_classification(
        self,
        classification: FloatClassification,
    ) -> KernelTerm {
        self.classification_with_bits(classification, self.evaluated_bits())
    }

    /// Executable truth tests also read a selected native If carried by a shared input.
    pub(crate) fn program_zero_test(self) -> KernelTerm {
        self.program_classification(FloatClassification::Zero)
    }

    pub(in crate::kernel) fn program_classification(
        self,
        classification: FloatClassification,
    ) -> KernelTerm {
        self.classification_with_bits(classification, self.constant_bits())
    }

    fn classification_with_bits(
        self,
        classification: FloatClassification,
        bits: Option<u64>,
    ) -> KernelTerm {
        let format = self.format();
        if let Some(bits) = bits {
            return KernelTerm::boolean_literal(format.classify_bits(bits, classification));
        }
        KernelTerm::float_classify(format, classification, self.retained_operand())
            .expect("float classification operand")
    }

    pub(in crate::kernel) fn exact_equality(self, right: Self, equal: bool) -> Option<Proposition> {
        let root = KernelTerm::float_identity(
            self.format(),
            [self.retained_operand(), right.retained_operand()],
        )
        .ok()?;
        Some(Proposition::condition_is(
            StoredConditionTerm::from_root(root)?,
            equal,
        ))
    }

    pub(crate) fn evaluated_comparison(
        self,
        operator: ComparisonOperator,
        right: Self,
    ) -> Option<KernelTerm> {
        self.comparison_with_bits(operator, right, Self::evaluated_bits)
    }

    /// Executable comparisons can read the selected arm of a closed conditional.
    pub(in crate::kernel) fn program_comparison(
        self,
        operator: ComparisonOperator,
        right: Self,
    ) -> Option<KernelTerm> {
        self.comparison_with_bits(operator, right, Self::constant_bits)
    }

    fn comparison_with_bits(
        self,
        operator: ComparisonOperator,
        right: Self,
        bits: impl Fn(Self) -> Option<u64>,
    ) -> Option<KernelTerm> {
        let format = self.format();
        if right.format() != format {
            return None;
        }
        if let Some(left) = bits(self)
            && let Some(right) = bits(right)
        {
            return Some(KernelTerm::boolean_literal(
                format.compare_bits(left, right, operator),
            ));
        }
        KernelTerm::float_compare(
            format,
            operator,
            [self.retained_operand(), right.retained_operand()],
        )
        .ok()
    }
}

impl<'a> BooleanOperandView<'a> {
    /// Check a closed float predicate at its written precision. Symbolic
    /// leaves keep their ordinary comparison and classification rules.
    pub(crate) fn closed_float_predicate_value(self) -> Option<bool> {
        if let Some([left, right]) = self.float_identity_operands() {
            return left.identity_value(right, FloatOperandView::closed_arithmetic_bits);
        }
        if let Some((format, operator, [left, right])) = self.float_comparison() {
            return Some(format.compare_bits(
                left.closed_arithmetic_bits()?,
                right.closed_arithmetic_bits()?,
                operator,
            ));
        }
        let (format, classification, operand) = self.float_classification()?;
        Some(format.classify_bits(operand.closed_arithmetic_bits()?, classification))
    }

    pub(crate) fn float_predicate(self) -> Option<FloatCondition<FloatOperandView<'a>>> {
        match self {
            Self::Shared(root) => root
                .read_float_condition(|operand| Ok(FloatOperandView::Shared(operand)))
                .ok()
                .map(|(_, predicate)| predicate),
        }
    }

    pub(crate) fn float_identity_operands(self) -> Option<[FloatOperandView<'a>; 2]> {
        let FloatCondition::Identity { left, right } = self.float_predicate()? else {
            return None;
        };
        Some([left, right])
    }

    pub(crate) fn float_comparison(
        self,
    ) -> Option<(
        KernelFloatType,
        ComparisonOperator,
        [FloatOperandView<'a>; 2],
    )> {
        let FloatCondition::Comparison {
            operator,
            left,
            right,
        } = self.float_predicate()?
        else {
            return None;
        };
        Some((left.format(), operator, [left, right]))
    }

    pub(crate) fn float_classification(
        self,
    ) -> Option<(KernelFloatType, FloatClassification, FloatOperandView<'a>)> {
        let FloatCondition::Classification {
            classification,
            value,
        } = self.float_predicate()?
        else {
            return None;
        };
        Some((value.format(), classification, value))
    }
}

impl<'a> FloatCondition<FloatOperandView<'a>> {
    pub(crate) fn operands(self) -> impl DoubleEndedIterator<Item = FloatOperandView<'a>> {
        let (first, second) = match self {
            Self::Identity { left, right } | Self::Comparison { left, right, .. } => {
                (left, Some(right))
            }
            Self::Classification { value, .. } => (value, None),
        };
        std::iter::once(first).chain(second)
    }

    /// Rebuild the written predicate, even when both mapped operands are literals.
    pub(in crate::kernel) fn try_rewrite(
        self,
        mut map: impl FnMut(FloatOperandView<'a>) -> Option<KernelTerm>,
    ) -> Option<KernelTerm> {
        match self {
            Self::Identity { left, right } => {
                KernelTerm::float_identity(left.format(), [map(left)?, map(right)?]).ok()
            }
            Self::Comparison {
                operator,
                left,
                right,
            } => KernelTerm::float_compare(left.format(), operator, [map(left)?, map(right)?]).ok(),
            Self::Classification {
                classification,
                value,
            } => KernelTerm::float_classify(value.format(), classification, map(value)?).ok(),
        }
    }

    /// Substitute the selected scalar operands, then apply the executable
    /// predicate's closed-value rule. Symbolic operands retain their spelling.
    pub(in crate::kernel) fn map_evaluated(
        self,
        mut map: impl FnMut(&OldMachineTerm) -> OldMachineTerm,
    ) -> StoredConditionTerm {
        self.map_evaluated_operands(|operand| {
            let written = operand.written_operand()?;
            let mapped = map(written);
            Some(if &mapped == written {
                operand.retained_operand()
            } else {
                FloatOperandView::Native(operand.format(), &mapped).retained_operand()
            })
        })
        .expect("rewriting preserves both float operand types")
    }

    pub(in crate::kernel) fn map_evaluated_operands(
        self,
        map: impl FnMut(FloatOperandView<'a>) -> Option<KernelTerm>,
    ) -> Option<StoredConditionTerm> {
        let root = self.try_rewrite(map)?;
        let predicate = BooleanOperandView::Shared(&root)
            .float_predicate()
            .expect("float predicate");
        let result = match predicate {
            FloatCondition::Identity { left, right } => {
                left.identity_value(right, FloatOperandView::constant_bits)
            }
            FloatCondition::Comparison {
                operator,
                left,
                right,
            } => left
                .constant_bits()
                .zip(right.constant_bits())
                .map(|(a, b)| left.format().compare_bits(a, b, operator)),
            FloatCondition::Classification {
                classification,
                value,
            } => value
                .constant_bits()
                .map(|bits| value.format().classify_bits(bits, classification)),
        };
        if let Some(value) = result {
            return Some(StoredConditionTerm::constant(value));
        }
        StoredConditionTerm::from_root(root)
    }

    /// A scalar worklist visits the written operands left to right and leaves
    /// their results in that order above its saved stack position.
    pub(in crate::kernel) fn rebuild_written(
        self,
        mut results: impl Iterator<Item = OldMachineTerm>,
    ) -> StoredConditionTerm {
        let mut import = KernelTermImport::for_exact_field_inputs();
        let root = self
            .try_rewrite(|operand| Some(import.float(operand.format(), &results.next()?)))
            .expect("one rewritten term per float predicate operand");
        StoredConditionTerm::from_root(root).expect("float predicate is Boolean")
    }
}

impl<'a> FloatOperandView<'a> {
    pub(crate) fn written_operand(self) -> Option<&'a OldMachineTerm> {
        self.old_form().or_else(|| {
            let Self::Shared(root) = self else {
                return None;
            };
            root.float_written_word()
        })
    }

    pub(crate) fn same_written_operand(self, other: Self) -> bool {
        if let (Self::Shared(left), Self::Shared(right)) = (self, other)
            && left == right
        {
            return true;
        }
        self.written_operand()
            .zip(other.written_operand())
            .is_some_and(|(left, right)| left == right)
    }
}

impl FloatOperandView<'_> {
    /// Native syntax identity, not IEEE numeric equality (NaNs and signed zero
    /// are therefore never folded here). Normalize only observation metadata.
    fn identity_value(self, other: Self, bits: impl Fn(Self) -> Option<u64>) -> Option<bool> {
        if self.syntax_equal(other) {
            Some(true)
        } else {
            Some(bits(self)? == bits(other)?)
        }
    }

    pub(crate) fn syntax_equal(self, other: Self) -> bool {
        if self.format() != other.format() {
            return false;
        }
        let root = |view| match view {
            Self::Shared(root) => root.clone(),
            Self::Native(format, value) => KernelTermImport::default().float(format, value),
        };
        let a = root(self);
        let b = root(other);
        crate::kernel::primitives::integer::observation_identity::normalize(&a)
            == crate::kernel::primitives::integer::observation_identity::normalize(&b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_predicates_retain_raw_nan_zero_and_conversion_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let empty_context = crate::kernel::PureFactContext::new();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let mut values = match format {
                KernelFloatType::Float32 => [
                    OldMachineTerm::constant(0x7fc01234),
                    OldMachineTerm::constant(0x80000000),
                    OldMachineTerm::constant(0),
                ],
                KernelFloatType::Float64 => [
                    OldMachineTerm::uint64_constant(0x7ff8000000001234),
                    OldMachineTerm::uint64_constant(0x8000000000000000),
                    OldMachineTerm::uint64_constant(0),
                ],
            }
            .to_vec();
            values.push(OldMachineTerm::var(Variable(999978)));
            values.push(OldMachineTerm::opaque_conversion(
                match format {
                    KernelFloatType::Float32 => "c_int32_to_float32",
                    KernelFloatType::Float64 => "c_int32_to_float64",
                },
                OldMachineTerm::var(Variable(999979)),
            ));
            for value in values {
                let mut predicates = vec![];
                for operator in [
                    ComparisonOperator::Equal,
                    ComparisonOperator::NotEqual,
                    ComparisonOperator::LessThan,
                    ComparisonOperator::LessEqual,
                    ComparisonOperator::GreaterThan,
                    ComparisonOperator::GreaterEqual,
                ] {
                    predicates.push(FloatCondition::Comparison {
                        operator,
                        left: Box::new(value.clone()),
                        right: Box::new(value.clone()),
                    });
                }
                for classification in [
                    FloatClassification::Finite,
                    FloatClassification::Infinite,
                    FloatClassification::Zero,
                    FloatClassification::Subnormal,
                    FloatClassification::Nan,
                ] {
                    predicates.push(FloatCondition::Classification {
                        classification,
                        value: Box::new(value.clone()),
                    });
                }
                for predicate in predicates {
                    let query = format.written_predicate(&predicate);
                    let root = query.root().unwrap();
                    let nested = StoredConditionTerm::boolean_equal_raw(
                        query.clone(),
                        StoredConditionTerm::constant(false),
                    );
                    let nested_root = nested.root().unwrap();
                    assert_eq!(
                        nested_root.children(),
                        &[root.clone(), KernelTerm::boolean_literal(false)]
                    );
                    assert!(!nested_root.has_cached_native_argument());
                    assert_eq!(empty_context.known_stored_condition_value(&query), None);
                    let context = empty_context
                        .clone()
                        .assume_condition_field(query.clone(), false);
                    assert_eq!(context.known_stored_condition_value(&query), Some(false));
                    let before = KernelTermExport::machine_export_count();
                    let round_trip = KernelTermExport::stored_condition(root).unwrap();
                    assert!(round_trip.operand_view().syntax_equal(query.operand_view()));
                    let written = round_trip.operand_view().float_predicate().unwrap();
                    assert_eq!(
                        written.map_operands(|operand| operand.written_operand().unwrap()),
                        predicate.map_operands(Box::as_ref)
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), before);
                }
            }
        }
    }

    #[test]
    fn float_predicate_syntax_keeps_width_operator_and_zero_bits() {
        let _session = crate::kernel::VerificationSession::enter();
        let predicate = |format, value| {
            KernelTermImport::default().float_condition(
                format,
                &FloatCondition::Classification {
                    classification: FloatClassification::Zero,
                    value: Box::new(value),
                },
            )
        };
        let positive = predicate(KernelFloatType::Float32, OldMachineTerm::constant(0));
        let negative = predicate(
            KernelFloatType::Float32,
            OldMachineTerm::constant(0x80000000),
        );
        let wide = predicate(KernelFloatType::Float64, OldMachineTerm::uint64_constant(0));
        assert!(
            !BooleanOperandView::Shared(&positive)
                .syntax_equal(BooleanOperandView::Shared(&negative))
        );
        assert!(
            !BooleanOperandView::Shared(&positive).syntax_equal(BooleanOperandView::Shared(&wide))
        );
    }
}
