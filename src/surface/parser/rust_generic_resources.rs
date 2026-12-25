//! A Rust sidecar's generic resources, written out at each type argument
//! list the sidecar names them at, by rewriting the sidecar's tokens as its
//! generic functions are.
//!
//! A generic resource, `resource cell<T: Copy>(c: *mut cells::Cell<T>) {
//! ... }`, describes memory for every type `T`. Each use names its type
//! arguments, `cell<T>(cell)` in a generic function's contract and
//! `cell<i32>(cell)` in its instance at `i32`, and each distinct list is a
//! resource of its own, `cell` with the arguments encoded in its name, whose
//! parameters and body are the generic one's at those types. Writing it out
//! gives each instance its struct layouts, as a generic function's instances
//! have theirs: `cells::Cell<i32>` is laid out as its fields are. An abstract
//! argument stays abstract in its instance, which binds it.
//!
//! Every other token is kept, with its position.

use super::rust_generic_traits::INSTANCE_SCALARS;
use super::rust_trait_objects::{Spanned, error_at, is_ident, matching};
use super::*;

/// A top-level generic `resource` block.
struct Block {
    /// The index of its first token, `abstract` when it is abstract.
    start: usize,
    /// The index of its `resource` keyword.
    keyword: usize,
    /// The index after its body.
    end: usize,
    /// The indices of its type parameter list's `<` and `>`.
    parameters: (usize, usize),
    /// Its type parameters' names.
    names: Vec<String>,
}

/// The generated definition and its uses share the resource's source name.
fn instance_name(resource: &str, arguments: &[String], is_object: bool) -> String {
    if let Some(name) = super::cpp_class_objects::object_resource_instance(resource, arguments) {
        return name;
    }
    if is_object {
        // Rust trait-object handles use the family computed by object_family.
        let mut family = resource.to_owned();
        for argument in arguments {
            crate::languages::rust::names::push_type_argument(
                &mut family,
                &argument.replace(' ', "_"),
            );
        }
        return family;
    }
    let arguments = arguments
        .iter()
        .map(|argument| crate::languages::rust::names::display_rust_names(argument))
        .collect::<Vec<_>>();
    format!("{resource}<{}>", arguments.join(", "))
}

/// Whether a Rust type argument is concrete, not an abstract type: a scalar,
/// or a crate type named by its path, `boxed::Cell`.
pub(super) fn rust_concrete(argument: &str) -> bool {
    INSTANCE_SCALARS.contains(&argument) || argument.contains("::")
}

/// Whether a C++ type argument is a scalar, `int`, `unsigned long` or Click's
/// `int32`, not an abstract type.
pub(super) fn cpp_concrete(argument: &str) -> bool {
    matches!(
        argument,
        "bool" | "Bool" | "char" | "float" | "double" | "int128" | "uint128"
    ) || cpp_integer(argument).is_some()
}

/// The name Clang prints for an integer type argument, however it is spelled:
/// an instance's own clauses and records, `Node<int>`, use that name, and one
/// type names one instance of a resource.
fn cpp_integer(argument: &str) -> Option<&'static str> {
    Some(match argument {
        "int8" | "int8_t" => "signed char",
        "int16" | "int16_t" => "short",
        "int32" | "int32_t" => "int",
        "int64" | "int64_t" | "ssize_t" => "long",
        "uint8" | "uint8_t" => "unsigned char",
        "uint16" | "uint16_t" => "unsigned short",
        "uint32" | "uint32_t" => "unsigned int",
        "uint64" | "uint64_t" | "size_t" | "uintptr_t" => "unsigned long",
        words => {
            let count = words.split_whitespace().count();
            let (integer, parsed) =
                crate::languages::c::integer_specifiers::parse(words.split_whitespace(), None)
                    .ok()
                    .flatten()?;
            if parsed != count {
                return None;
            }
            match integer {
                InterfaceType::Int8 => "signed char",
                InterfaceType::Int16 => "short",
                InterfaceType::Int32 => "int",
                InterfaceType::Int64(LongRank::Long) => "long",
                InterfaceType::Int64(LongRank::LongLong) => "long long",
                InterfaceType::UInt8 => "unsigned char",
                InterfaceType::UInt16 => "unsigned short",
                InterfaceType::UInt32 => "unsigned int",
                InterfaceType::UInt64(LongRank::Long) => "unsigned long",
                InterfaceType::UInt64(LongRank::LongLong) => "unsigned long long",
                _ => return None,
            }
        }
    })
}

/// Writes out each generic resource at its own type parameters and at each
/// type argument list a use names, in place of its block, and renames each
/// use, `cell<i32>(...)`, to the instance it names. `written`, the indices
/// of the written function instances' tokens, is returned at their new
/// indices.
#[allow(clippy::type_complexity)]
pub(super) fn expand_generic_resources(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    written: BTreeSet<usize>,
    concrete: fn(&str) -> bool,
    object_instances: &BTreeMap<String, BTreeSet<Vec<String>>>,
) -> Result<(Vec<Token>, Vec<SourcePosition>, BTreeSet<usize>), ClickError> {
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let mut blocks = BTreeMap::<String, Block>::new();
    let mut depth = 0i32;
    for index in 0..source.len() {
        if depth == 0
            && is_ident(source.get(index), "resource")
            && let Some((name, mut block)) = block_at(&source, index, concrete)?
            && {
                // An abstract resource's instances are abstract too.
                if index > 0 && is_ident(source.get(index - 1), "abstract") {
                    block.start = index - 1;
                }
                blocks.insert(name.clone(), block).is_some()
            }
        {
            return Err(error_at(
                &source[index].1,
                format!("duplicate generic resource `{name}`"),
            ));
        }
        match source[index].0 {
            Token::LBrace | Token::LParen | Token::LBracket => depth += 1,
            Token::RBrace | Token::RParen | Token::RBracket => depth -= 1,
            _ => {}
        }
    }
    if blocks.is_empty() && object_instances.is_empty() {
        let (tokens, positions) = source.into_iter().unzip();
        return Ok((tokens, positions, written));
    }
    // Each generic resource is written at its own parameters, which checks
    // its body once for every type, and at each list a use names.
    let mut instances = blocks
        .iter()
        .map(|(name, block)| {
            let mut arguments = BTreeSet::from([block.names.clone()]);
            arguments.extend(object_instances.get(name).into_iter().flatten().cloned());
            (name.clone(), arguments)
        })
        .collect::<BTreeMap<_, _>>();
    let inside_block = |index: usize| {
        blocks
            .values()
            .any(|block| block.start <= index && index < block.end)
    };
    let mut uses = BTreeMap::<usize, (String, Vec<String>, usize)>::new();
    for index in 0..source.len() {
        let Some((name, arguments, after)) = use_at(
            &source,
            index,
            &blocks,
            object_instances,
            concrete("crate::Type"),
        ) else {
            continue;
        };
        let arity = blocks
            .get(&name)
            .map(|block| block.names.len())
            .or_else(|| object_instances.get(&name)?.first().map(Vec::len))
            .expect("a use names a generic resource");
        if arity != arguments.len() {
            return Err(error_at(
                &source[index].1,
                format!(
                    "the generic resource `{name}` takes {} type arguments",
                    arity
                ),
            ));
        }
        if !inside_block(index)
            && let Some(local) = instances.get_mut(&name)
        {
            local.insert(arguments.clone());
        }
        uses.insert(index, (name, arguments, after));
    }
    // A body's use of a generic resource is at the instance's arguments,
    // so each instance written may need another, until none is new.
    let mut pending = instances
        .iter()
        .flat_map(|(name, lists)| lists.iter().map(move |list| (name.clone(), list.clone())))
        .collect::<Vec<_>>();
    while let Some((name, arguments)) = pending.pop() {
        let block = &blocks[&name];
        let substitution = block
            .names
            .iter()
            .zip(&arguments)
            .collect::<BTreeMap<_, _>>();
        for (_, (used, used_arguments, _)) in uses.range(block.start..block.end) {
            let used_arguments = used_arguments
                .iter()
                .map(|argument| substitution.get(argument).map_or(argument, |a| a).clone())
                .collect::<Vec<_>>();
            if let Some(local) = instances.get_mut(used)
                && local.insert(used_arguments.clone())
            {
                pending.push((used.clone(), used_arguments));
            }
        }
    }
    let mut output = Vec::with_capacity(source.len());
    let mut moved = BTreeSet::new();
    let name_instance = |name: &str, arguments: &[String]| {
        instance_name(name, arguments, object_instances.contains_key(name))
    };
    let mut index = 0;
    while index < source.len() {
        if written.contains(&index) {
            moved.insert(output.len());
        }
        if let Some((name, block)) = blocks.iter().find(|(_, block)| block.start == index) {
            for arguments in &instances[name] {
                output.extend(instance(
                    &source,
                    block,
                    name,
                    arguments,
                    &uses,
                    concrete,
                    &name_instance,
                ));
            }
            index = block.end;
            continue;
        }
        if let Some((name, arguments, after)) = uses.get(&index) {
            output.push((
                Token::Ident(name_instance(name, arguments)),
                source[index].1.clone(),
            ));
            index = *after;
            continue;
        }
        output.push(source[index].clone());
        index += 1;
    }
    let (tokens, positions) = output.into_iter().unzip();
    Ok((tokens, positions, moved))
}

/// The generic `resource` block at `start`, with its name, when it has a
/// type parameter list of abstract types, `<T>` or `<T: Copy>`.
fn block_at(
    source: &[Spanned],
    start: usize,
    concrete: fn(&str) -> bool,
) -> Result<Option<(String, Block)>, ClickError> {
    let Some((Token::Ident(name), _)) = source.get(start + 1) else {
        return Ok(None);
    };
    let open = start + 2;
    if source.get(open).map(|(token, _)| token) != Some(&Token::LessThan) {
        return Ok(None);
    }
    let position = &source[start].1;
    let close = matching(source, open)
        .ok_or_else(|| error_at(position, "unterminated resource type parameters"))?;
    let names = abstract_parameters(source, open, close, concrete).ok_or_else(|| {
        error_at(
            position,
            "a generic resource's type parameters are abstract types, `<T>` or `<T: Copy>`",
        )
    })?;
    if source.get(close + 1).map(|(token, _)| token) != Some(&Token::LParen) {
        return Err(error_at(
            position,
            "expected `(` after a resource's type parameters",
        ));
    }
    let unterminated = || error_at(position, "unterminated `resource` block");
    let parameters_end = matching(source, close + 1).ok_or_else(unterminated)?;
    if source.get(parameters_end + 1).map(|(token, _)| token) != Some(&Token::LBrace) {
        return Err(error_at(position, "expected a generic resource's body"));
    }
    let end = matching(source, parameters_end + 1).ok_or_else(unterminated)? + 1;
    Ok(Some((
        name.clone(),
        Block {
            start,
            keyword: start,
            end,
            parameters: (open, close),
            names,
        },
    )))
}

/// The names of the type parameters between `<` at `open` and `>` at
/// `close`, when each is abstract: a name bound by `Copy` and `Clone` only.
pub(super) fn abstract_parameters(
    source: &[Spanned],
    open: usize,
    close: usize,
    concrete: fn(&str) -> bool,
) -> Option<Vec<String>> {
    let mut names = Vec::new();
    let mut at = open + 1;
    while at < close {
        let Some((Token::Ident(name), _)) = source.get(at) else {
            return None;
        };
        if concrete(name) {
            return None;
        }
        names.push(name.clone());
        at += 1;
        if source[at].0 == Token::Colon {
            at += 1;
            while at < close && source[at].0 != Token::Comma {
                if !is_ident(source.get(at), "Copy")
                    && !is_ident(source.get(at), "Clone")
                    && source[at].0 != Token::Plus
                {
                    return None;
                }
                at += 1;
            }
        }
        if at < close && source[at].0 == Token::Comma {
            at += 1;
        }
    }
    Some(names)
}

/// A use of a generic resource at `index`, `cell<i32>(`, with the resource,
/// its type arguments and the index after its `>`. An argument may be a path,
/// `boxed::Cell`, when `paths`: a language whose concrete arguments include
/// its types' paths. C++ has none, and each integer argument takes its Clang
/// name (`cpp_integer`).
fn use_at(
    source: &[Spanned],
    index: usize,
    blocks: &BTreeMap<String, Block>,
    object_instances: &BTreeMap<String, BTreeSet<Vec<String>>>,
    paths: bool,
) -> Option<(String, Vec<String>, usize)> {
    let (Token::Ident(name), _) = source.get(index)? else {
        return None;
    };
    if let Some(block) = blocks.get(name) {
        if index == block.keyword + 1 {
            return None;
        }
    } else if !object_instances.contains_key(name) {
        return None;
    }
    if source.get(index + 1)?.0 != Token::LessThan {
        return None;
    }
    let close = matching(source, index + 1)?;
    if source.get(close + 1)?.0 != Token::LParen {
        return None;
    }
    // Each argument is its words, `unsigned int` in C++, or a path,
    // `boxed::Cell`, whose segments `::` joins.
    let mut arguments = Vec::new();
    let mut argument = String::new();
    let mut joined = false;
    for (token, _) in &source[index + 2..close] {
        match token {
            Token::Ident(word) => {
                if !argument.is_empty() && !joined {
                    argument.push(' ');
                }
                argument.push_str(word);
                joined = false;
            }
            Token::ColonColon if paths && !argument.is_empty() && !joined => {
                argument.push_str("::");
                joined = true;
            }
            Token::Comma if !argument.is_empty() && !joined => {
                arguments.push(std::mem::take(&mut argument))
            }
            _ => return None,
        }
    }
    if argument.is_empty() || joined {
        return None;
    }
    arguments.push(argument);
    if !paths {
        for argument in &mut arguments {
            if let Some(integer) = cpp_integer(argument) {
                *argument = integer.to_string();
            }
        }
    }
    Some((name.clone(), arguments, close + 1))
}

/// The generic resource `block`, `name`, written out at `arguments`: its
/// parameters and body with each type parameter read as its argument, and
/// its abstract arguments bound. The instance name occupies a single token.
fn instance(
    source: &[Spanned],
    block: &Block,
    name: &str,
    arguments: &[String],
    uses: &BTreeMap<usize, (String, Vec<String>, usize)>,
    concrete: fn(&str) -> bool,
    name_instance: &impl Fn(&str, &[String]) -> String,
) -> Vec<Spanned> {
    let position = source[block.start].1.clone();
    let substitution = block
        .names
        .iter()
        .zip(arguments)
        .collect::<BTreeMap<_, _>>();
    let substituted = |word: &String| -> String {
        substitution
            .get(word)
            .map_or(word, |argument| argument)
            .clone()
    };
    let mut tokens = source[block.start..=block.keyword].to_vec();
    tokens.push((
        Token::Ident(name_instance(name, arguments)),
        position.clone(),
    ));
    let abstract_arguments = arguments
        .iter()
        .filter(|argument| !concrete(argument))
        .collect::<BTreeSet<_>>();
    if !abstract_arguments.is_empty() {
        tokens.push((Token::LessThan, position.clone()));
        for (at, argument) in abstract_arguments.into_iter().enumerate() {
            if at > 0 {
                tokens.push((Token::Comma, position.clone()));
            }
            tokens.push((Token::Ident(argument.clone()), position.clone()));
        }
        tokens.push((Token::GreaterThan, position));
    }
    let mut index = block.parameters.1 + 1;
    while index < block.end {
        // A use of a generic resource in the body is at the substituted
        // arguments.
        if let Some((used, used_arguments, after)) = uses.get(&index) {
            let used_arguments = used_arguments.iter().map(substituted).collect::<Vec<_>>();
            tokens.push((
                Token::Ident(name_instance(used, &used_arguments)),
                source[index].1.clone(),
            ));
            index = *after;
            continue;
        }
        match &source[index] {
            (Token::Ident(word), position) => {
                for part in substituted(word).split_whitespace() {
                    for (segment, name) in part.split("::").enumerate() {
                        if segment > 0 {
                            tokens.push((Token::ColonColon, position.clone()));
                        }
                        tokens.push((Token::Ident(name.to_string()), position.clone()));
                    }
                }
            }
            spanned => tokens.push(spanned.clone()),
        }
        index += 1;
    }
    tokens
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_cpp_integer_type_names_one_instance() {
        let source = "resource cells<T>(p: T*) {} \
                      owns cells<int>(p); owns cells<int32>(p); owns cells<int32_t>(p); \
                      owns cells<unsigned>(p); owns cells<uint32>(p); owns cells<double>(p);";
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let (tokens, _, _) = expand_generic_resources(
            tokens,
            positions,
            BTreeSet::new(),
            cpp_concrete,
            &BTreeMap::new(),
        )
        .unwrap();
        // Each instance's own definition names it once more.
        for (name, occurrences) in [
            ("cells<T>", 1),
            ("cells<int>", 4),
            ("cells<unsigned int>", 3),
            ("cells<double>", 2),
        ] {
            let token = Token::Ident(name.into());
            let found = tokens.iter().filter(|other| **other == token).count();
            assert_eq!(found, occurrences, "{name}");
        }
    }

    #[test]
    fn generic_resource_names_use_the_written_type_arguments() {
        let source = "resource nodes<T>(p: *mut T) {} \
                      resource nodes_A1_T(p: i32) {} \
                      owns nodes<T>(p); owns nodes<i32>(p);";
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let (tokens, _, _) = expand_generic_resources(
            tokens,
            positions,
            BTreeSet::new(),
            rust_concrete,
            &BTreeMap::new(),
        )
        .unwrap();
        for (name, occurrences) in [("nodes<T>", 2), ("nodes<i32>", 2), ("nodes_A1_T", 1)] {
            let token = Token::Ident(name.into());
            assert_eq!(
                tokens
                    .iter()
                    .filter(|candidate| **candidate == token)
                    .count(),
                occurrences,
                "{name}"
            );
        }

        assert_eq!(
            instance_name("nodes", &["unsigned long".into(), "int".into()], false),
            "nodes<unsigned long, int>"
        );
        let trait_family = "__rust_q_I6_shapes_I5_Shape_I6_object";
        assert_eq!(
            instance_name(trait_family, &["T".into()], true),
            format!("{trait_family}_A1_T")
        );
    }
}
