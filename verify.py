"""Stream the published I–V files and compare them with the repository's SHA-256 list."""
from hashlib import sha256
from pathlib import Path
from subprocess import PIPE, Popen

BASE = "https://converge.fast/research/absolute-shtukas/"
manifest = Path(__file__).with_name("SHA256SUMS")
failures = []
for line in manifest.read_text(encoding="utf-8").splitlines():
    expected, path = line.split("  ", 1)
    digest = sha256()
    with Popen(["curl", "--fail", "--silent", "--show-error", "--max-time", "90",
                "--url", BASE + path], stdout=PIPE) as response:
        for block in iter(lambda: response.stdout.read(1024 * 128), b""):
            digest.update(block)
    if response.returncode or digest.hexdigest() != expected:
        print("Check failed", path)
        failures.append(path)
    else:
        print("OK", path)
if failures:
    raise SystemExit(f"{len(failures)} files unavailable or changed")
