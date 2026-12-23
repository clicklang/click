//! Which symbols a crate's sources define. Rust mangles an item's name unless
//! `#[no_mangle]` or `#[export_name]` says otherwise. The extracted program
//! holds only what the crate's roots reach, so this reads every source file.
use super::crate_inputs::SourceFiles;
use crate::languages::c::syntax::compiler_builtins::takes_unwritten_calls;
use proc_macro2::{Delimiter, Ident, Span, TokenStream, TokenTree};
use std::collections::BTreeSet;

const NO_MANGLE: &str = "no_mangle";
const EXPORT_NAME: &str = "export_name";

fn spelling(ident: &Ident) -> String {
    let text = ident.to_string();
    text.strip_prefix("r#").map_or(text.clone(), str::to_owned)
}

fn is_punct(token: &TokenTree, expected: char) -> bool {
    matches!(token, TokenTree::Punct(p) if p.as_char() == expected)
}

/// Refuse a crate that links an item under a symbol whose calls it does not
/// write, or that does so through a macro of its own that hides the symbol.
pub(super) fn check<'a>(
    files: impl Iterator<Item = (&'a str, &'a [u8])> + Clone,
) -> Result<(), String> {
    // Most crates hold neither word.
    if !files
        .clone()
        .any(|(_, bytes)| holds(bytes, NO_MANGLE) || holds(bytes, EXPORT_NAME))
    {
        return Ok(());
    }
    let mut own_macros = BTreeSet::new();
    let mut scanned = Vec::new();
    for (name, bytes) in files {
        let attributes = holds(bytes, NO_MANGLE) || holds(bytes, EXPORT_NAME);
        if !attributes && !holds(bytes, "macro_rules") {
            continue;
        }
        match lex(bytes) {
            Some(tokens) => {
                collect_macros(tokens.clone(), &mut own_macros);
                scanned.push((name, tokens));
            }
            None if name.ends_with(".rs") => {
                return Err(format!("{name}: the source does not lex as Rust tokens"));
            }
            // What does not lex, such as an included image, is not compiled.
            None => {}
        }
    }
    for (name, tokens) in scanned {
        scan(tokens, &own_macros, false)
            .map_err(|(span, why)| format!("{name}:{}: {why}", span.start().line))?;
    }
    Ok(())
}

pub(super) fn check_files(files: &SourceFiles) -> Result<(), String> {
    check(
        files
            .iter()
            .map(|(name, bytes)| (name.as_str(), bytes.as_slice())),
    )
}

fn holds(bytes: &[u8], word: &str) -> bool {
    bytes.windows(word.len()).any(|w| w == word.as_bytes())
}

fn lex(bytes: &[u8]) -> Option<TokenStream> {
    let text = std::str::from_utf8(bytes).ok()?;
    // A first line `#!/bin/...` is no token.
    let text = match text.strip_prefix("#!") {
        Some(rest) if !rest.trim_start().starts_with('[') => {
            &text[text.find('\n').unwrap_or(text.len())..]
        }
        _ => text,
    };
    text.parse().ok()
}

fn collect_macros(tokens: TokenStream, names: &mut BTreeSet<String>) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    for (at, token) in tokens.iter().enumerate() {
        if let Some(name) = defined_macro(&tokens[..at]) {
            names.insert(name);
        }
        if let TokenTree::Group(group) = token {
            collect_macros(group.stream(), names);
        }
    }
}

/// The macro whose body follows `before`, as in `macro_rules! name { ... }`.
fn defined_macro(before: &[TokenTree]) -> Option<String> {
    match before {
        [.., TokenTree::Ident(rules), bang, TokenTree::Ident(name)]
            if is_punct(bang, '!') && spelling(rules) == "macro_rules" =>
        {
            Some(spelling(name))
        }
        _ => None,
    }
}

/// `in_own_macro` holds in the definition or the arguments of a macro of the
/// crate, where the name after an attribute need not be that of its item.
fn scan(
    tokens: TokenStream,
    own_macros: &BTreeSet<String>,
    in_own_macro: bool,
) -> Result<(), (Span, String)> {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    for (at, token) in tokens.iter().enumerate() {
        match token {
            TokenTree::Ident(ident)
                if in_own_macro && matches!(spelling(ident).as_str(), NO_MANGLE | EXPORT_NAME) =>
            {
                return Err((ident.span(), unreadable(&spelling(ident))));
            }
            TokenTree::Group(group) => {
                let before = &tokens[..at];
                if group.delimiter() == Delimiter::Bracket {
                    let item = match before {
                        [.., hash] if is_punct(hash, '#') => Some(&tokens[at + 1..]),
                        // `#![...]` stands inside its item.
                        [.., hash, bang] if is_punct(hash, '#') && is_punct(bang, '!') => None,
                        _ => {
                            scan(group.stream(), own_macros, in_own_macro)?;
                            continue;
                        }
                    };
                    scan_attribute(group.stream(), item, in_own_macro)?;
                    continue;
                }
                let of_own_macro = match before {
                    [.., TokenTree::Ident(name), bang] if is_punct(bang, '!') => {
                        own_macros.contains(&spelling(name))
                    }
                    _ => defined_macro(before).is_some(),
                };
                scan(group.stream(), own_macros, in_own_macro || of_own_macro)?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// `attribute` is what stands in `#[...]`, `item` what follows it. An inner
/// attribute has no `item`: its name stands before it.
fn scan_attribute(
    attribute: TokenStream,
    item: Option<&[TokenTree]>,
    in_own_macro: bool,
) -> Result<(), (Span, String)> {
    let tokens: Vec<TokenTree> = attribute.into_iter().collect();
    for (at, token) in tokens.iter().enumerate() {
        let ident = match token {
            // `unsafe(no_mangle)` and `cfg_attr(unix, no_mangle)`.
            TokenTree::Group(group) => {
                scan_attribute(group.stream(), item, in_own_macro)?;
                continue;
            }
            TokenTree::Ident(ident) => ident,
            _ => continue,
        };
        let word = spelling(ident);
        let symbol = match word.as_str() {
            NO_MANGLE if in_own_macro => None,
            NO_MANGLE => item.and_then(item_name),
            EXPORT_NAME => literal(&tokens[at + 1..]),
            _ => continue,
        };
        match symbol {
            Some(symbol) if takes_unwritten_calls(&symbol) => {
                return Err((
                    ident.span(),
                    format!(
                        "an item linked as `{symbol}` is not supported: the compiler and Rust's \
                         standard library use that symbol for the C library's or the runtime's \
                         own, so calls this crate does not write would reach the item, and the \
                         compiler may assume what a call to it does; link it under another name"
                    ),
                ));
            }
            Some(_) => {}
            None => return Err((ident.span(), unreadable(&word))),
        }
    }
    Ok(())
}

/// The name in `pub extern "C" fn name` or `static mut NAME`, after any more
/// attributes.
fn item_name(item: &[TokenTree]) -> Option<String> {
    let mut declared = false;
    for token in item {
        match token {
            TokenTree::Ident(ident) => match (declared, spelling(ident).as_str()) {
                (false, "fn" | "static") => declared = true,
                (true, "mut") => {}
                (true, name) => return Some(name.to_owned()),
                (false, _) => {}
            },
            TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => return None,
            _ if declared => return None,
            _ => {}
        }
    }
    None
}

fn literal(after: &[TokenTree]) -> Option<String> {
    let [equals, TokenTree::Literal(literal), ..] = after else {
        return None;
    };
    if !is_punct(equals, '=') {
        return None;
    }
    let text = syn::parse_str::<syn::LitStr>(&literal.to_string()).ok()?;
    // LLVM drops a leading `\x01`, and `memcpy@@V` also defines `memcpy`.
    let symbol = text.value();
    let symbol = symbol.trim_start_matches('\x01');
    Some(symbol.split('@').next().unwrap_or(symbol).to_owned())
}

fn unreadable(word: &str) -> String {
    format!(
        "this `{word}` is not supported: the symbol it gives an item cannot be read here, and one \
         the compiler or the standard library uses is refused; write `#[{word}]` before the \
         function, outside a macro of this crate, with a symbol name in a plain string literal; \
         the function's body may use the macro"
    )
}

#[test]
fn symbols_that_take_unwritten_calls_are_refused_wherever_they_are_written() {
    let check = |source: &str| check([("u.rs", source.as_bytes())].into_iter());
    for (source, expected) in [
        ("#[no_mangle] pub extern \"C\" fn memcpy() {}", "`memcpy`"),
        (
            "mod a { #[unsafe(no_mangle)] #[inline] fn abs(x: i32) {} }",
            "`abs`",
        ),
        (
            "#[cfg_attr(unix, no_mangle)] static mut write: i32 = 0;",
            "`write`",
        ),
        ("#[export_name = \"mem\\x63py\"] fn own() {}", "`memcpy`"),
        ("#[r#no_mangle] fn r#memset() {}", "`memset`"),
        ("cfg_if! { #[no_mangle] fn memcpy() {} }", "`memcpy`"),
        ("#[export_name = \"\\x01memcpy\"] fn own() {}", "`memcpy`"),
        ("#[export_name = r\"memcpy@@V\"] fn own() {}", "`memcpy`"),
        (
            "fn memcpy() { #![unsafe(no_mangle)] }",
            "cannot be read here",
        ),
        (
            "fn own() { # /* */ ! [export_name = \"memcpy\"] }",
            "`memcpy`",
        ),
        (
            "#[export_name = concat!(\"mem\", \"cpy\")] fn own() {}",
            "cannot be read here",
        ),
        (
            "#[cfg_attr(unix, export_name = include_str!(\"n\"))] fn own() {}",
            "cannot be read here",
        ),
        ("#!/bin/x\n#[no_mangle] fn memcpy() {}", "u.rs:2:"),
        (
            "macro_rules! m { ($n:ident) => { #[no_mangle] fn $n() {} } }",
            "cannot be read here",
        ),
        (
            "macro_rules! m { ($a:meta, $n:ident) => { #[$a] fn $n() {} } } m!(no_mangle, memcpy);",
            "cannot be read here",
        ),
        (
            "m! { #[no_mangle] fn fine() as memcpy {} } mod a { macro_rules! m { () => {} } }",
            "cannot be read here",
        ),
    ] {
        let error = check(source).expect_err(source);
        assert!(error.contains(expected), "{source}: {error}");
    }
    for source in [
        "#[no_mangle] pub fn checked_step() {} fn memcpy() {}",
        "#[export_name = \"own_abs\"] pub fn abs() {}",
        "#![allow(unused)] fn abs() { #![export_name = \"own_abs\"] }",
        "/// Not `#[no_mangle]` or `export_name`.\nfn f() { \"no_mangle\"; }",
        "#[allow(no_mangle_generic_items)] fn f() {}",
        "cfg_if! { #[no_mangle] fn checked_step() {} }",
        "macro_rules! m { () => {} } #[no_mangle] fn checked_step() { m!(); }",
        "fn f(x: bool) { if !x { #[no_mangle] fn checked_step() {} } }",
    ] {
        check(source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
    // A macro defined in another file of the crate.
    let files = [
        ("a.rs", "macro_rules! m { () => {} }"),
        ("u.rs", "m! { #[no_mangle] fn fine() {} }"),
    ];
    let error = super::symbols::check(files.iter().map(|(name, text)| (*name, text.as_bytes())))
        .unwrap_err();
    assert!(error.starts_with("u.rs:1:"), "{error}");
}
