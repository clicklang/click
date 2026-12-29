//! Concrete Rust methods have one source of truth for their signature and
//! contract. Read only the Rust signature here. Click parses the body with
//! the caller's types in scope, just for the methods that caller imports.
use super::super::{
    names,
    schema::{Enum, Type, Variant},
};
use std::collections::BTreeMap;
use std::sync::LazyLock;

pub(in crate::languages::rust) struct Method<'a> {
    pub name: String,
    pub parameters: Vec<(String, Type)>,
    pub result: Type,
    pub contract: &'a str,
}

/// Rust's opaque ParseIntError is distinguished by its IntErrorKind.
/// Import its bundled unit variants as a named payload of Result.
pub(in crate::languages::rust) fn parse_int_error() -> Enum {
    let source = include_str!("../../../../library/rust/num.interface.click");
    let decl =
        syn::parse_str::<syn::ItemEnum>(source.trim().strip_prefix("spec ").expect("spec enum"))
            .expect("bundled Rust error enum");
    let variants = decl
        .variants
        .into_iter()
        .map(|v| {
            assert!(matches!(v.fields, syn::Fields::Unit) && v.discriminant.is_none());
            Variant {
                name: v.ident.to_string(),
                fields: vec![],
                field_names: vec![],
            }
        })
        .collect();
    Enum {
        name: decl.ident.to_string(),
        has_drop: false,
        generic: None,
        arguments: vec![],
        variants,
    }
}

fn scalar(name: &str) -> Option<Type> {
    use Type::*;
    [I8, I16, I32, I64, Isize, U8, U16, U32, U64, Usize, Bool]
        .into_iter()
        .find(|ty| ty.scalar_name() == Some(name))
}

fn simple(ty: &syn::Type) -> Option<String> {
    let syn::Type::Path(path) = ty else {
        return None;
    };
    path.path.get_ident().map(ToString::to_string)
}

fn concrete_type(ty: &syn::Type) -> Option<Type> {
    match ty {
        syn::Type::Reference(r) if r.mutability.is_none() => match r.elem.as_ref() {
            syn::Type::Slice(slice) if simple(&slice.elem)?.as_str() == "u8" => {
                Some(Type::slice_ref(Type::U8, false))
            }
            inner if simple(inner)?.as_str() == "str" => Some(Type::str_ref()),
            inner => Some(Type::Reference {
                mutable: false,
                pointee: Box::new(scalar(&simple(inner)?)?),
            }),
        },
        syn::Type::Tuple(tuple) if tuple.elems.len() >= 2 => Some(Type::Tuple {
            components: tuple
                .elems
                .iter()
                .map(concrete_type)
                .collect::<Option<_>>()?,
        }),
        syn::Type::Path(path)
            if path.path.segments.len() == 1 && path.path.segments[0].ident == "Option" =>
        {
            let syn::PathArguments::AngleBracketed(args) = &path.path.segments[0].arguments else {
                return None;
            };
            let syn::GenericArgument::Type(payload) = args.args.first()? else {
                return None;
            };
            let argument = match concrete_type(payload)? {
                ty if ty.is_str_ref() => "&str",
                ty => ty.scalar_name()?,
            };
            (args.args.len() == 1).then(|| Type::Enum {
                name: names::option_type_name(argument),
            })
        }
        syn::Type::Path(path)
            if path.path.segments.len() == 1 && path.path.segments[0].ident == "Result" =>
        {
            let syn::PathArguments::AngleBracketed(args) = &path.path.segments[0].arguments else {
                return None;
            };
            let mut args = args.args.iter();
            let (Some(syn::GenericArgument::Type(ok)), Some(syn::GenericArgument::Type(err)), None) =
                (args.next(), args.next(), args.next())
            else {
                return None;
            };
            let ok = concrete_type(ok)?.scalar_name()?;
            let err = simple(err)?;
            (err == "ParseIntError").then(|| Type::Enum {
                name: names::result_type_name(ok, &err),
            })
        }
        _ => scalar(&simple(ty)?),
    }
}

fn parse(contract: &str) -> Option<Method<'_>> {
    let (header, _) = contract.strip_prefix("fn ")?.split_once('{')?;
    let (owner, signature) = header.split_once("::")?;
    let signature = syn::parse_str::<syn::Signature>(&format!("fn {signature}")).ok()?;
    if !signature.generics.params.is_empty()
        || signature.generics.where_clause.is_some()
        || signature.variadic.is_some()
    {
        return None;
    }
    let mut parameters = Vec::new();
    for input in signature.inputs {
        let syn::FnArg::Typed(arg) = input else {
            return None;
        };
        let syn::Pat::Ident(binding) = *arg.pat else {
            return None;
        };
        parameters.push((binding.ident.to_string(), concrete_type(&arg.ty)?));
    }
    let receiver = if owner == "str" {
        Type::str_ref()
    } else {
        scalar(owner)?
    };
    // Keep &self intact so calls still require read access to the receiver.
    let actual = &parameters.first()?.1;
    if actual != &receiver
        && !matches!(actual, Type::Reference { mutable: false, pointee }
            if receiver.is_integer() && **pointee == receiver)
    {
        return None;
    }
    let syn::ReturnType::Type(_, result) = signature.output else {
        return None;
    };
    Some(Method {
        name: names::qualified_name([owner, &signature.ident.to_string()]),
        parameters,
        result: concrete_type(&result)?,
        contract,
    })
}

// Keep registration scoped to the supplied sources. Only trusted,
// embedded files enter the process-wide registry below.
fn registry<'a>(
    sources: impl IntoIterator<Item = &'a str>,
) -> Result<BTreeMap<String, Method<'a>>, String> {
    let mut methods = BTreeMap::new();
    for source in sources {
        for line in source
            .lines()
            .map(str::trim)
            .filter(|s| !s.is_empty() && !s.starts_with("//"))
        {
            let method = parse(line)
                .ok_or_else(|| format!("unsupported concrete Rust interface: {line}"))?;
            if methods.insert(method.name.clone(), method).is_some() {
                return Err(format!("duplicate concrete Rust interface: {line}"));
            }
        }
    }
    Ok(methods)
}

pub(in crate::languages::rust) fn lookup(name: &str) -> Option<&'static Method<'static>> {
    static METHODS: LazyLock<BTreeMap<String, Method<'static>>> = LazyLock::new(|| {
        registry([super::INTEGER_LIBRARY, super::STR_LIBRARY])
            .expect("valid bundled Rust interfaces")
    });
    METHODS.get(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concrete_signatures_come_from_the_declaration() {
        let method = parse("fn u32::example(word: u32, n: u8) -> bool { ensures true; }").unwrap();
        assert_eq!(method.name, names::qualified_name(["u32", "example"]));
        assert_eq!(
            method.parameters,
            [("word".to_owned(), Type::U32), ("n".to_owned(), Type::U8)]
        );
        assert_eq!(method.result, Type::Bool);
        assert!(
            registry([method.contract])
                .unwrap()
                .contains_key(&method.name)
        );
        assert!(registry([method.contract, method.contract]).is_err());
        assert!(lookup(&method.name).is_none());
        let borrowed = parse("fn u8::example(b: &u8) -> bool { ensures true; }").unwrap();
        assert!(
            matches!(&borrowed.parameters[0].1, Type::Reference { mutable: false, pointee } if **pointee == Type::U8)
        );
        for invalid in [
            "fn u8::example(b: &u16) -> bool { ensures true; }",
            "fn u8::example(b: &mut u8) -> bool { ensures true; }",
            "fn str::example(s: &[u8]) -> bool { ensures true; }",
            "fn str::example(s: &mut str) -> bool { ensures true; }",
            "fn u32::example<T>(word: u32) -> bool { ensures true; }",
            "fn u32::example(word: i32) -> bool { ensures true; }",
        ] {
            assert!(parse(invalid).is_none(), "{invalid}");
        }
    }
}
