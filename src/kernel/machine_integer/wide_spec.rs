//! Definedness and mathematical results for 128-bit specification arithmetic.
use crate::kernel::eval::SpecDivision;
use crate::kernel::{
    IntegerTerm, KernelTerm, MachineBinaryOp, MachineIntegerType, MachineOperandView,
    ProofObligation, Proposition,
};

/// Keep a representable result in its written format. The logical result
/// can still name a mathematical value whose definedness debt is unpaid.
pub(in crate::kernel) fn result_root(
    destination: MachineIntegerType,
    result: &IntegerTerm,
) -> crate::kernel::KernelTerm {
    use crate::kernel::{KernelTermImport, MachineIntegerConstant};
    if let Some(constant) = result
        .as_const()
        .and_then(|constant| MachineIntegerConstant::from_integer(destination, constant))
    {
        return KernelTerm::machine_word(destination, constant.bits());
    }
    let integer = KernelTermImport::default().integer(&result.clone().into());
    KernelTerm::integer_to_machine(destination, integer).expect("Integer source")
}

/// Use one producer for native and shared specification inputs. Unlike
/// a signed product, unsigned ring operations stay at their own width
/// and have no range obligation, even at intermediate nodes.
pub(in crate::kernel) fn apply(
    op: MachineBinaryOp,
    division: SpecDivision,
    (a, left): (MachineIntegerType, MachineOperandView<'_>),
    (b, right): (MachineIntegerType, MachineOperandView<'_>),
) -> Option<(KernelTerm, Option<ProofObligation>)> {
    if a == MachineIntegerType::UInt128 && b == a && op.is_uint128_operator() {
        // Shifts count in the original width. Keep the bound even if a
        // constant result could otherwise be simplified.
        let domain = if op.is_shift() {
            let valid = crate::kernel::IntegerComparisonOperator::LessThan.condition(
                right.observe(b)?,
                IntegerTerm::constant_i64(i64::from(a.bits())),
            );
            (valid.producer_view().constant() != Some(true)).then(|| {
                ProofObligation::evaluation_domain(Proposition::condition_is(valid, true))
                    .with_context("shift count is less than the word width")
            })
        } else {
            None
        };
        return Some((
            KernelTerm::machine_binary_folded(a, op, [left, right]),
            domain,
        ));
    }
    let destination = result_type(op, a, b)?;
    let (result, obligation) = result_and_domain(
        op,
        division,
        destination,
        left.observe(a)?,
        right.observe(b)?,
    );
    Some((result_root(destination, &result), obligation))
}

fn result_type(
    op: MachineBinaryOp,
    a: MachineIntegerType,
    b: MachineIntegerType,
) -> Option<MachineIntegerType> {
    use MachineIntegerType as T;
    match op {
        MachineBinaryOp::Multiply
            if (a == T::Int128 || b == T::Int128) && a != T::UInt128 && b != T::UInt128 =>
        {
            Some(T::Int128)
        }
        MachineBinaryOp::Divide | MachineBinaryOp::Remainder if a == b && a.bits() == 128 => {
            Some(a)
        }
        _ => None,
    }
}

fn result_and_domain(
    op: MachineBinaryOp,
    division: SpecDivision,
    destination: MachineIntegerType,
    left: IntegerTerm,
    right: IntegerTerm,
) -> (IntegerTerm, Option<ProofObligation>) {
    let mut domain = Vec::new();
    let mut require = |proposition: Proposition| {
        if proposition
            .literal_condition()
            .is_none_or(|(actual, expected)| actual != expected)
        {
            domain.push(proposition);
        }
    };
    let result = if op == MachineBinaryOp::Multiply {
        let product = IntegerTerm::multiply(left, right);
        let (min, max) = destination.bounds();
        require(Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::GreaterEqual
                .condition(product.clone(), IntegerTerm::constant(min)),
            true,
        ));
        require(Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .condition(product.clone(), IntegerTerm::constant(max)),
            true,
        ));
        product
    } else {
        if division == SpecDivision::CDefined {
            require(Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .condition(right.clone(), IntegerTerm::constant_i64(0)),
                false,
            ));
        }
        if destination == MachineIntegerType::Int128 {
            let min = crate::kernel::IntegerComparisonOperator::Equal
                .condition(left.clone(), IntegerTerm::constant(i128::MIN.into()));
            let minus_one = crate::kernel::IntegerComparisonOperator::Equal
                .condition(right.clone(), IntegerTerm::constant_i64(-1));
            // Either operand excludes MIN / -1. Keep this disjunction scoped
            // with the other domain debts, never as an assumed path fact.
            if min.producer_view().constant() != Some(false)
                && minus_one.producer_view().constant() != Some(false)
            {
                require(Proposition::Or(
                    Box::new(Proposition::condition_is(min, false)),
                    Box::new(Proposition::condition_is(minus_one, false)),
                ));
            }
        }
        if op == MachineBinaryOp::Remainder {
            IntegerTerm::truncating_remainder(left, right)
        } else {
            IntegerTerm::truncating_quotient(left, right)
        }
    };
    let obligation = Proposition::arithmetic_domain(domain).map(|domain| {
        ProofObligation::evaluation_domain(domain)
            .with_context("wide arithmetic expression is defined")
    });
    (result, obligation)
}
