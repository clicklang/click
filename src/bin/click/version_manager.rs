use super::version_dispatch::{
    binary_filename, click_home, normalize_version, project_pin, project_pin_path,
    selected_version, version_binary,
};
use flate2::read::GzDecoder;
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{self, File, OpenOptions},
    io::{BufReader, Read, Write},
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};
use tar::Archive;

const PACKAGE_NAME: &str = env!("CARGO_PKG_NAME");
const PACKAGE_VERSION: &str = env!("CARGO_PKG_VERSION");
const RELEASE_BINARY: &str = "click";

struct TemporaryDirectory(PathBuf);

impl Drop for TemporaryDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `click upgrade`, `click version` with its subcommand, and the language
/// commands `click add`, `click remove` and `click languages`.
pub fn entry_with(command: &str, arguments: Vec<String>) -> Result<(), String> {
    let is_help = |arguments: &[String]| matches!(arguments, [argument] if argument == "--help" || argument == "-h");
    if is_help(&arguments) {
        println!("{}", usage());
        return Ok(());
    }
    match command {
        "upgrade" => upgrade_command(&arguments),
        "add" => add_language_command(&arguments),
        "remove" => remove_language_command(&arguments),
        "languages" => languages_command(&arguments),
        "version" => {
            let Some((subcommand, arguments)) = arguments.split_first() else {
                return Err(usage().to_string());
            };
            if is_help(arguments) {
                println!("{}", usage());
                return Ok(());
            }
            match subcommand.as_str() {
                "add" => add_command(arguments),
                "use" => use_command(arguments),
                "default" => default_command(arguments),
                "list" => list_command(arguments),
                "remove" => remove_command(arguments),
                _ => Err(usage().to_string()),
            }
        }
        _ => Err(usage().to_string()),
    }
}

fn usage() -> &'static str {
    "version-manager commands:
  click upgrade
  click add <cpp|rust>
  click remove <cpp|rust>
  click languages
  click version add <VERSION|latest>
  click version use [VERSION|--unset]
  click version default [VERSION]
  click version list
  click version remove <VERSION>"
}

/// Installs the latest release and makes it the global default.
fn upgrade_command(arguments: &[String]) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err(usage().to_string());
    }
    let version = latest_version()?;
    let languages = current_languages()?;
    install_version(&version)?;
    carry_languages(&languages, &version);
    default_command(std::slice::from_ref(&version))
}

/// The version the launcher runs here: the nearest project pin, then the
/// global default, then the launcher's own.
fn current_version() -> Result<String, String> {
    Ok(selected_version(RELEASE_BINARY)?.unwrap_or_else(|| PACKAGE_VERSION.to_string()))
}

/// The front ends installed for the current version, which a newly added
/// version receives too.
fn current_languages() -> Result<Vec<&'static Frontend>, String> {
    let home = click_home()?;
    let version = current_version()?;
    Ok(FRONTENDS
        .iter()
        .filter(|frontend| {
            (frontend.check)(&frontend_path(&home, &version, frontend), &version).is_ok()
        })
        .copied()
        .collect())
}

/// Installs `languages` for `version`. A language the release does not ship
/// for this host is reported and skipped: the version itself is installed.
fn carry_languages(languages: &[&Frontend], version: &str) {
    for frontend in languages {
        if let Err(error) = install_frontend(frontend, version) {
            eprintln!(
                "click: warning: {} was not added to Click {version}: {error}",
                frontend.language
            );
        }
    }
}

fn frontend_path(home: &Path, version: &str, frontend: &Frontend) -> PathBuf {
    home.join("versions")
        .join(version)
        .join("frontends")
        .join(frontend.directory)
}

/// The front end a language name names; C needs none.
fn language(name: &str) -> Result<&'static Frontend, String> {
    match name.to_ascii_lowercase().as_str() {
        "cpp" | "c++" => Ok(&CPP_FRONTEND),
        "rust" => Ok(&RUST_FRONTEND),
        "c" => Err("C is built into Click; it needs no front end".into()),
        _ => Err(format!(
            "unknown language `{name}`; the languages to add are `cpp` and `rust`"
        )),
    }
}

/// `click add LANGUAGE`: installs its front end for the current version.
fn add_language_command(arguments: &[String]) -> Result<(), String> {
    let [name] = arguments else {
        return Err(usage().to_string());
    };
    let frontend = language(name)?;
    let version = current_version()?;
    if !release_is_installed(&click_home()?, &version) {
        return Err(format!(
            "Click {version} is not installed; run `click version add {version}` first"
        ));
    }
    install_frontend(frontend, &version)
}

/// `click remove LANGUAGE`: removes its front end from the current version.
fn remove_language_command(arguments: &[String]) -> Result<(), String> {
    let [name] = arguments else {
        return Err(usage().to_string());
    };
    let frontend = language(name)?;
    let version = current_version()?;
    let path = frontend_path(&click_home()?, &version, frontend);
    if !path.exists() {
        println!(
            "The {} front end is not installed for Click {version}.",
            frontend.language
        );
        return Ok(());
    }
    if frontend.directory == "rust" {
        remove_cargo_click(&click_home()?, &version)?;
    }
    fs::remove_dir_all(&path)
        .map_err(|error| format!("could not remove {}: {error}", path.display()))?;
    println!(
        "Removed the {} front end from Click {version}.",
        frontend.language
    );
    Ok(())
}

/// `click languages`: what the current version verifies, and how to add
/// what it does not.
fn languages_command(arguments: &[String]) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err(usage().to_string());
    }
    let home = click_home()?;
    let version = current_version()?;
    let host = host_target()?;
    println!("Languages for Click {version}:");
    println!("  c     built in");
    for (name, frontend) in [("c++", &CPP_FRONTEND), ("rust", &RUST_FRONTEND)] {
        let status = match (frontend.check)(&frontend_path(&home, &version, frontend), &version) {
            Ok(detail) => format!("installed ({detail})"),
            Err(_) if frontend.hosts.contains(&host.as_str()) => {
                format!("not installed; run `click add {}`", frontend.command_name)
            }
            Err(_) => format!("not available for {host}"),
        };
        println!("  {name:<5} {status}");
    }
    Ok(())
}

/// Removes an installed version that neither the global default nor this
/// project's pin selects.
fn remove_command(arguments: &[String]) -> Result<(), String> {
    let [argument] = arguments else {
        return Err(usage().to_string());
    };
    let version = normalize_version(argument)?;
    let home = click_home()?;
    let destination = home.join("versions").join(&version);
    if !destination.exists() {
        return Err(format!("Click {version} is not installed"));
    }
    let selected = |text: Option<String>| text.is_some_and(|text| text.trim() == version);
    if selected(fs::read_to_string(home.join("default")).ok()) {
        return Err(format!(
            "Click {version} is the global default; select another with `click version default VERSION` first"
        ));
    }
    if selected(project_pin()?) {
        return Err(format!(
            "this project pins Click {version}; change the pin with `click version use` first"
        ));
    }
    remove_cargo_click(&click_home()?, &version)?;
    fs::remove_dir_all(&destination)
        .map_err(|error| format!("could not remove {}: {error}", destination.display()))?;
    println!("Removed Click {version}.");
    Ok(())
}

/// `click version add VERSION`: installs a version, with the languages the
/// current version has.
fn add_command(arguments: &[String]) -> Result<(), String> {
    let [requested] = arguments else {
        return Err(usage().to_string());
    };
    let version = if requested == "latest" {
        latest_version()?
    } else {
        normalize_version(requested)?
    };
    let languages = current_languages()?;
    install_version(&version)?;
    carry_languages(&languages, &version);
    Ok(())
}

/// A language front end published beside each Click release as
/// `click-{directory}-frontend-{target}.tar.gz`, holding one `{directory}/`
/// tree that installs to `versions/<v>/frontends/{directory}`.
struct Frontend {
    language: &'static str,
    /// The hosts each release ships this front end for.
    hosts: &'static [&'static str],
    /// The name `click add` takes.
    command_name: &'static str,
    directory: &'static str,
    /// Checks an unpacked or installed tree; returns the version to list.
    check: fn(&Path, &str) -> Result<String, String>,
}

const FRONTEND_HOSTS: &[&str] = &["x86_64-unknown-linux-gnu", "aarch64-apple-darwin"];

const RUST_FRONTEND: Frontend = Frontend {
    language: "Rust",
    hosts: FRONTEND_HOSTS,
    command_name: "rust",
    directory: "rust",
    check: check_rust_bundle,
};

const CPP_FRONTEND: Frontend = Frontend {
    language: "C++",
    hosts: FRONTEND_HOSTS,
    command_name: "cpp",
    directory: "cpp",
    check: check_cpp_bundle,
};

const FRONTENDS: [&Frontend; 2] = [&CPP_FRONTEND, &RUST_FRONTEND];

fn install_frontend(frontend: &Frontend, version: &str) -> Result<(), String> {
    let Frontend {
        language,
        directory,
        check,
        hosts,
        ..
    } = *frontend;
    let target = host_target()?;
    if !hosts.contains(&target.as_str()) {
        return Err(format!(
            "a pinned {language} frontend bundle is not yet available for {target}; Click itself remains installed"
        ));
    }
    let home = click_home()?;
    let destination = home
        .join("versions")
        .join(version)
        .join("frontends")
        .join(directory);
    if destination.exists() {
        check(&destination, version)?;
        if directory == "rust" {
            install_cargo_click(&home, version)?;
        }
        println!("{language} frontend for Click {version} is already installed.");
        return Ok(());
    }
    let temporary = temporary_directory(&home)?;
    let name = format!("click-{directory}-frontend-{target}.tar.gz");
    let base = format!(
        "https://github.com/{}/releases/download/v{version}",
        release_repository()?
    );
    let archive = temporary.0.join(&name);
    let checksum = temporary.0.join(format!("{name}.sha256"));
    download(&format!("{base}/{name}"), &archive)?;
    download(&format!("{base}/{name}.sha256"), &checksum)?;
    verify_sha256(&archive, &checksum)?;
    Archive::new(GzDecoder::new(
        File::open(&archive).map_err(|e| e.to_string())?,
    ))
    .unpack(&temporary.0)
    .map_err(|e| format!("could not unpack {language} frontend: {e}"))?;
    let bundle = temporary.0.join(directory);
    check(&bundle, version)?;
    fs::create_dir_all(destination.parent().unwrap()).map_err(|e| e.to_string())?;
    fs::rename(bundle, &destination)
        .map_err(|e| format!("could not install {language} frontend: {e}"))?;
    if directory == "rust" {
        install_cargo_click(&home, version)?;
    }
    println!("Installed {language} frontend for Click {version} ({target}).");
    Ok(())
}

// The optional launcher is a relative link so CLICK_HOME can move.
// Never run the build tool from Click, including during installation.
fn cargo_link(version: &str) -> PathBuf {
    PathBuf::from("../versions")
        .join(version)
        .join("frontends/rust/bin/cargo-click")
}

fn install_cargo_click(home: &Path, version: &str) -> Result<(), String> {
    #[cfg(unix)]
    {
        let bin = home.join("bin");
        fs::create_dir_all(&bin).map_err(|e| e.to_string())?;
        let link = bin.join("cargo-click");
        if link.exists() && !link.is_symlink() {
            return Err(format!("existing file at {}", link.display()));
        }
        let stage = temporary_directory(home)?;
        let temp = stage.0.join("cargo-click");
        std::os::unix::fs::symlink(cargo_link(version), &temp)
            .and_then(|_| fs::rename(temp, link))
            .map_err(|e| format!("install cargo-click: {e}"))?;
    }
    Ok(())
}
fn remove_cargo_click(home: &Path, version: &str) -> Result<(), String> {
    let link = home.join("bin/cargo-click");
    if fs::read_link(&link).ok() == Some(cargo_link(version)) {
        fs::remove_file(link).map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// Read a front end's `frontend.json`, within its byte bound.
fn frontend_manifest(bundle: &Path, language: &str) -> Result<serde_json::Value, String> {
    let path = bundle.join("frontend.json");
    if fs::metadata(&path)
        .map_err(|e| format!("{language} frontend manifest: {e}"))?
        .len()
        > 64 << 10
    {
        return Err(format!(
            "{language} frontend manifest exceeds its byte bound"
        ));
    }
    serde_json::from_reader(
        File::open(path).map_err(|e| format!("{language} frontend manifest: {e}"))?,
    )
    .map_err(|e| format!("{language} frontend manifest: {e}"))
}

fn check_rust_bundle(bundle: &Path, version: &str) -> Result<String, String> {
    let manifest = frontend_manifest(bundle, "Rust")?;
    if manifest["schema"] != 1
        || manifest["click_version"] != version
        || manifest["host"] != host_target()?.as_str()
        || manifest["charon"] != "bin/charon"
        || manifest["driver"] != "bin/charon-driver"
        || manifest["rustc"] != "runtime/bin/rustc"
        || manifest["sysroot"] != "runtime"
        || ["extractor_version", "extractor_revision", "compiler_commit"]
            .iter()
            .any(|key| manifest[key].as_str().is_none_or(str::is_empty))
        || !bundle.join("bin/cargo-click").is_file()
        || !bundle.join("bin/charon").is_file()
        || !bundle.join("bin/charon-driver").is_file()
        || !bundle.join("runtime/bin/rustc").is_file()
        || !bundle
            .join("runtime/lib/rustlib/x86_64-unknown-linux-gnu/lib")
            .is_dir()
    {
        return Err(format!(
            "Rust frontend bundle is incomplete or does not match Click {version}"
        ));
    }
    Ok(manifest["extractor_version"].as_str().unwrap().to_string())
}

/// The installed layout `src/languages/cpp/runtime.rs` resolves: the
/// exporter, with the pinned Clang's builtin headers beside it.
fn check_cpp_bundle(bundle: &Path, version: &str) -> Result<String, String> {
    let manifest = frontend_manifest(bundle, "C++")?;
    let profile: serde_json::Value =
        serde_json::from_str(include_str!("../../languages/cpp/frontend-profile.json"))
            .map_err(|e| format!("C++ frontend profile: {e}"))?;
    if manifest["schema"] != 1
        || manifest["click_version"] != version
        || host_target().is_ok_and(|host| manifest["host"] != host.as_str())
        || manifest["exporter"] != "click-cpp-exporter"
        || manifest["resource_dir"] != "clang-resource"
        || ["exporter_version", "clang_version", "artifact_schema"]
            .iter()
            .any(|key| manifest[key] != profile[key])
        || !bundle.join("click-cpp-exporter").is_file()
        || !bundle.join("clang-resource/include/stddef.h").is_file()
    {
        return Err(format!(
            "C++ frontend bundle is incomplete or does not match Click {version}"
        ));
    }
    Ok(format!(
        "{} (Clang {})",
        profile["exporter_version"].as_str().unwrap_or_default(),
        profile["clang_version"].as_str().unwrap_or_default()
    ))
}

fn install_version(version: &str) -> Result<(), String> {
    let home = click_home()?;
    let destination = home.join("versions").join(version);
    if release_is_installed(&home, version) {
        println!("Click {version} is already installed.");
        return Ok(());
    }
    if destination.exists() {
        return Err(format!(
            "the Click {version} installation at {} is incomplete; remove it before retrying",
            destination.display()
        ));
    }

    let target = host_target()?;
    let temporary = temporary_directory(&home)?;
    let staged_version = temporary.0.join("version");
    let staged_bin = staged_version.join("bin");
    fs::create_dir_all(&staged_bin)
        .map_err(|error| format!("could not prepare Click {version} install: {error}"))?;

    if version == PACKAGE_VERSION && is_installed_launcher(&home) {
        let launcher_bin = home.join("bin");
        let current = launcher_bin.join(binary_filename(RELEASE_BINARY));
        if !current.is_file() {
            return Err(format!(
                "the Click launcher directory did not contain {}",
                current.display()
            ));
        }
        fs::copy(&current, staged_bin.join(binary_filename(RELEASE_BINARY)))
            .map_err(|error| format!("could not stage {}: {error}", current.display()))?;
    } else {
        download_and_extract(version, &target, &temporary.0, &staged_bin)?;
    }

    if !staged_bin.join(binary_filename(RELEASE_BINARY)).is_file() {
        return Err(format!(
            "the release archive did not contain {RELEASE_BINARY}"
        ));
    }
    let versions = home.join("versions");
    fs::create_dir_all(&versions)
        .map_err(|error| format!("could not create {}: {error}", versions.display()))?;
    fs::rename(&staged_version, &destination).map_err(|error| {
        format!(
            "could not install Click {version} at {}: {error}",
            destination.display()
        )
    })?;
    println!("Installed Click {version} for {target}.");
    Ok(())
}

fn is_installed_launcher(home: &Path) -> bool {
    let Ok(current) = env::current_exe().and_then(|path| path.canonicalize()) else {
        return false;
    };
    let launcher = home.join("bin").join(binary_filename("click"));
    launcher
        .canonicalize()
        .map(|path| current == path)
        .unwrap_or(false)
}

fn download_and_extract(
    version: &str,
    target: &str,
    temporary: &Path,
    staged_bin: &Path,
) -> Result<(), String> {
    let repository = release_repository()?;
    let tag = format!("v{version}");
    let archive_name = format!("{PACKAGE_NAME}-{target}.tar.gz");
    let base = format!("https://github.com/{repository}/releases/download/{tag}");
    let archive_path = temporary.join(&archive_name);
    let checksum_path = temporary.join(format!("{archive_name}.sha256"));

    download(&format!("{base}/{archive_name}"), &archive_path)?;
    download(&format!("{base}/{archive_name}.sha256"), &checksum_path)?;
    verify_sha256(&archive_path, &checksum_path)?;

    let extracted = temporary.join("archive");
    fs::create_dir_all(&extracted)
        .map_err(|error| format!("could not prepare archive extraction: {error}"))?;
    let file = File::open(&archive_path)
        .map_err(|error| format!("could not read {}: {error}", archive_path.display()))?;
    let decoder = GzDecoder::new(file);
    let mut archive = Archive::new(decoder);
    archive
        .unpack(&extracted)
        .map_err(|error| format!("could not safely extract Click {version}: {error}"))?;

    let filename = binary_filename(RELEASE_BINARY);
    let source = find_binary(&extracted, &filename)?
        .ok_or_else(|| format!("the Click {version} archive did not contain {filename}"))?;
    fs::copy(&source, staged_bin.join(&filename)).map_err(|error| {
        format!(
            "could not install {filename} from {}: {error}",
            source.display()
        )
    })?;
    Ok(())
}

fn find_binary(directory: &Path, expected_name: &str) -> Result<Option<PathBuf>, String> {
    let entries = fs::read_dir(directory)
        .map_err(|error| format!("could not inspect {}: {error}", directory.display()))?;
    for entry in entries {
        let entry = entry.map_err(|error| format!("could not inspect archive entry: {error}"))?;
        let file_type = entry
            .file_type()
            .map_err(|error| format!("could not inspect archive entry: {error}"))?;
        let path = entry.path();
        if file_type.is_dir() {
            if let Some(binary) = find_binary(&path, expected_name)? {
                return Ok(Some(binary));
            }
        } else if file_type.is_file() && entry.file_name() == expected_name {
            return Ok(Some(path));
        }
    }
    Ok(None)
}

fn verify_sha256(archive: &Path, checksum_file: &Path) -> Result<(), String> {
    let checksum = fs::read_to_string(checksum_file)
        .map_err(|error| format!("could not read release checksum: {error}"))?;
    let expected = checksum
        .split_whitespace()
        .find(|word| word.len() == 64 && word.bytes().all(|byte| byte.is_ascii_hexdigit()))
        .ok_or_else(|| "the release checksum file did not contain a SHA-256 digest".to_string())?
        .to_ascii_lowercase();

    let mut reader = BufReader::new(
        File::open(archive)
            .map_err(|error| format!("could not read {}: {error}", archive.display()))?,
    );
    let mut digest = Sha256::new();
    let mut buffer = [0_u8; 16 * 1024];
    loop {
        let count = reader
            .read(&mut buffer)
            .map_err(|error| format!("could not hash {}: {error}", archive.display()))?;
        if count == 0 {
            break;
        }
        digest.update(&buffer[..count]);
    }
    let mut actual = String::with_capacity(64);
    for byte in digest.finalize() {
        actual.push_str(&format!("{byte:02x}"));
    }
    if actual != expected {
        return Err(format!(
            "SHA-256 mismatch for {}: expected {expected}, got {actual}",
            archive.display()
        ));
    }
    Ok(())
}

fn latest_version() -> Result<String, String> {
    let repository = release_repository()?;
    let url = format!("https://api.github.com/repos/{repository}/releases/latest");
    let response = curl_output(&url)?;
    let value: serde_json::Value = serde_json::from_slice(&response)
        .map_err(|error| format!("GitHub returned invalid release metadata: {error}"))?;
    let tag = value
        .get("tag_name")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| "GitHub's latest release response did not contain tag_name".to_string())?;
    normalize_version(tag)
}

fn release_repository() -> Result<String, String> {
    let repository = env::var("CLICK_RELEASE_REPOSITORY").unwrap_or_else(|_| {
        env!("CARGO_PKG_REPOSITORY")
            .trim_start_matches("https://github.com/")
            .trim_end_matches(".git")
            .to_string()
    });
    let mut parts = repository.split('/');
    let owner = parts.next().unwrap_or_default();
    let name = parts.next().unwrap_or_default();
    let valid_part = |part: &str| {
        !part.is_empty()
            && part
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.'))
    };
    if !valid_part(owner) || !valid_part(name) || parts.next().is_some() {
        return Err(
            "CLICK_RELEASE_REPOSITORY must be a GitHub repository in owner/name form".to_string(),
        );
    }
    Ok(format!("{owner}/{name}"))
}

fn host_target() -> Result<String, String> {
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        return Ok("aarch64-apple-darwin".to_string());
    }
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    {
        return Ok("x86_64-apple-darwin".to_string());
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64", target_env = "musl"))]
    {
        return Ok("aarch64-unknown-linux-musl".to_string());
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "musl"))]
    {
        return Ok("x86_64-unknown-linux-musl".to_string());
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64", not(target_env = "musl")))]
    {
        return Ok("aarch64-unknown-linux-gnu".to_string());
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64", not(target_env = "musl")))]
    {
        return Ok("x86_64-unknown-linux-gnu".to_string());
    }
    #[cfg(all(target_os = "windows", target_arch = "aarch64"))]
    {
        return Ok("aarch64-pc-windows-msvc".to_string());
    }
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        return Ok("x86_64-pc-windows-msvc".to_string());
    }
    #[allow(unreachable_code)]
    Err(format!(
        "prebuilt Click releases do not support this platform ({}/{})",
        env::consts::OS,
        env::consts::ARCH
    ))
}

fn curl_output(url: &str) -> Result<Vec<u8>, String> {
    let output = crate::installed_tool("curl")?
        .arg("--disable")
        .args([
            "--fail",
            "--location",
            "--silent",
            "--show-error",
            "--proto",
            "=https",
            "--tlsv1.2",
            "--connect-timeout",
            "15",
            "--max-time",
            "300",
            "--header",
            "Accept: application/vnd.github+json",
            "--header",
            "User-Agent: clicklang",
            url,
        ])
        .output()
        .map_err(|error| format!("could not run curl to download Click: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "could not download {url}: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(output.stdout)
}

fn download(url: &str, destination: &Path) -> Result<(), String> {
    let output = crate::installed_tool("curl")?
        .arg("--disable")
        .args([
            "--fail",
            "--location",
            "--silent",
            "--show-error",
            "--proto",
            "=https",
            "--tlsv1.2",
            "--connect-timeout",
            "15",
            "--max-time",
            "600",
            "--header",
            "User-Agent: clicklang",
            "--output",
        ])
        .arg(destination)
        .arg(url)
        .output()
        .map_err(|error| format!("could not run curl to download Click: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "could not download {url}: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(())
}

fn temporary_directory(home: &Path) -> Result<TemporaryDirectory, String> {
    let root = home.join("tmp");
    fs::create_dir_all(&root)
        .map_err(|error| format!("could not create {}: {error}", root.display()))?;
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    for attempt in 0..16 {
        let path = root.join(format!("install-{}-{nonce}-{attempt}", std::process::id()));
        match fs::create_dir(&path) {
            Ok(()) => return Ok(TemporaryDirectory(path)),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(error) => {
                return Err(format!("could not create {}: {error}", path.display()));
            }
        }
    }
    Err(format!(
        "could not allocate a temporary directory under {}",
        root.display()
    ))
}

fn install_is_present(version: &str) -> Result<bool, String> {
    Ok(release_is_installed(&click_home()?, version))
}

fn release_is_installed(home: &Path, version: &str) -> bool {
    version_binary(home, version, RELEASE_BINARY).is_file()
}

fn use_command(arguments: &[String]) -> Result<(), String> {
    let cwd =
        env::current_dir().map_err(|error| format!("could not read current directory: {error}"))?;
    match arguments {
        [] => match project_pin()? {
            Some(version) => println!("Project Click version: {}", normalize_version(&version)?),
            None => println!("No Click version is pinned for this project."),
        },
        [argument] if argument == "--unset" => {
            let pin = project_pin_path()?.unwrap_or_else(|| cwd.join(".click-version"));
            match fs::remove_file(&pin) {
                Ok(()) => println!("Removed the Click version pin at {}.", pin.display()),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    println!("No Click version pin exists in {}.", cwd.display())
                }
                Err(error) => {
                    return Err(format!("could not remove {}: {error}", pin.display()));
                }
            }
        }
        [argument] => {
            let version = normalize_version(argument)?;
            if !install_is_present(&version)? {
                return Err(format!(
                    "Click {version} is not installed; run `click version add {version}`"
                ));
            }
            let pin = project_pin_path()?.unwrap_or_else(|| cwd.join(".click-version"));
            replace_file(&pin, format!("{version}\n").as_bytes())?;
            println!("Pinned Click {version} for {}.", cwd.display());
        }
        _ => return Err(usage().to_string()),
    }
    Ok(())
}

fn default_command(arguments: &[String]) -> Result<(), String> {
    let path = click_home()?.join("default");
    match arguments {
        [] => match fs::read_to_string(&path) {
            Ok(value) => println!("Global Click default: {}", normalize_version(&value)?),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                println!("No global Click default is set.")
            }
            Err(error) => {
                return Err(format!(
                    "could not read global Click default at {}: {error}",
                    path.display()
                ));
            }
        },
        [argument] => {
            let version = normalize_version(argument)?;
            if !install_is_present(&version)? {
                return Err(format!(
                    "Click {version} is not installed; run `click version add {version}`"
                ));
            }
            replace_file(&path, format!("{version}\n").as_bytes())?;
            println!("Set the global Click default to {version}.");
        }
        _ => return Err(usage().to_string()),
    }
    Ok(())
}

fn list_command(arguments: &[String]) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err(usage().to_string());
    }
    let home = click_home()?;
    let versions = home.join("versions");
    let default = match fs::read_to_string(home.join("default")) {
        Ok(value) => Some(value),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => return Err(format!("could not read global Click default: {error}")),
    };
    let project = project_pin()?;
    let mut installed = Vec::new();
    match fs::read_dir(&versions) {
        Ok(entries) => {
            for entry in entries {
                let entry =
                    entry.map_err(|error| format!("could not read installed versions: {error}"))?;
                if entry
                    .file_type()
                    .map_err(|error| format!("could not inspect installed version: {error}"))?
                    .is_dir()
                {
                    let version = entry.file_name().to_string_lossy().into_owned();
                    if release_is_installed(&home, &version) {
                        installed.push(version);
                    }
                }
            }
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(format!("could not read {}: {error}", versions.display())),
    }
    installed.sort();
    if installed.is_empty() {
        println!("No Click versions are installed.");
        return Ok(());
    }
    for version in installed {
        let global_marker = if default.as_deref().map(str::trim) == Some(version.as_str()) {
            " (default)"
        } else {
            ""
        };
        let project_marker = if project.as_deref().map(str::trim) == Some(version.as_str()) {
            " (project)"
        } else {
            ""
        };
        let frontends = versions.join(&version).join("frontends");
        let rust = check_rust_bundle(&frontends.join("rust"), &version).map_or_else(
            |_| String::new(),
            |charon| format!(" (Rust frontend: Charon {charon})"),
        );
        let cpp = check_cpp_bundle(&frontends.join("cpp"), &version).map_or_else(
            |_| String::new(),
            |exporter| format!(" (C++ frontend: exporter {exporter})"),
        );
        println!("{version}{global_marker}{project_marker}{rust}{cpp}");
    }
    Ok(())
}

fn replace_file(path: &Path, contents: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .ok_or_else(|| format!("{} has no parent directory", path.display()))?;
    fs::create_dir_all(parent)
        .map_err(|error| format!("could not create {}: {error}", parent.display()))?;
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let name = path
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned();
    let temporary = parent.join(format!(".{name}.tmp-{}-{nonce}", std::process::id()));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)
        .map_err(|error| format!("could not create {}: {error}", temporary.display()))?;
    if let Err(error) = file.write_all(contents).and_then(|_| file.sync_all()) {
        let _ = fs::remove_file(&temporary);
        return Err(format!("could not write {}: {error}", temporary.display()));
    }
    drop(file);

    if path.exists() {
        let backup = parent.join(format!(".{name}.backup-{}-{nonce}", std::process::id()));
        fs::rename(path, &backup).map_err(|error| {
            format!(
                "could not preserve {} while updating it: {error}",
                path.display()
            )
        })?;
        if let Err(error) = fs::rename(&temporary, path) {
            let _ = fs::rename(&backup, path);
            let _ = fs::remove_file(&temporary);
            return Err(format!("could not update {}: {error}", path.display()));
        }
        let _ = fs::remove_file(backup);
    } else {
        fs::rename(&temporary, path)
            .map_err(|error| format!("could not update {}: {error}", path.display()))?;
    }
    Ok(())
}
