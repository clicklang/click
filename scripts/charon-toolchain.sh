# Shared compiler runtime identity for native Charon extraction.
charon_profile_path="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)/src/languages/rust/charon-profile.json"
# Keep this usable by the system Bash 3.2 on macOS.
{
    IFS= read -r CHARON_TOOLCHAIN
    IFS= read -r CHARON_COMPILER_COMMIT
} < <(python3 - "$charon_profile_path" <<'PYPROFILE'
import json, sys
from pathlib import Path
profile = json.loads(Path(sys.argv[1]).read_text())
print(profile["toolchain"])
print(profile["compiler_commit"])
PYPROFILE
)
# Charon runs natively, including when rustc checks a different target.
CHARON_TARGET=x86_64-unknown-linux-gnu
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) CHARON_HOST=aarch64-apple-darwin ;;
    *) CHARON_HOST=x86_64-unknown-linux-gnu ;;
esac
CHARON_SYSROOT="${RUSTUP_HOME:-$HOME/.rustup}/toolchains/$CHARON_TOOLCHAIN-$CHARON_HOST"
CHARON_UPDATE_HASH="${RUSTUP_HOME:-$HOME/.rustup}/update-hashes/$CHARON_TOOLCHAIN-$CHARON_HOST"
