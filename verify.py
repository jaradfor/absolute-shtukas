"""Verify website mirrors or check an offline copy supplied as the first argument."""
from hashlib import sha256
from pathlib import Path
from subprocess import PIPE, Popen
import argparse
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("directory",type=Path,nargs="?")
directory=parser.parse_args().directory
base="https://converge.fast/research/absolute-shtukas/"
for line in Path(__file__).with_name("SHA256SUMS").read_text().splitlines():
    expected,path=line.split("  ",1)
    if Path(path).is_absolute() or ".." in Path(path).parts:
        raise SystemExit("Unexpected path")
    digest=sha256()
    if directory:
        digest.update((directory/path).read_bytes())
    else:
        with Popen(["curl","-fsS","--max-time","90","--url",base+path],stdout=PIPE) as response:
            for block in iter(lambda:response.stdout.read(131072),b""):
                digest.update(block)
        if response.returncode:
            raise SystemExit("Download failed for "+path)
    if digest.hexdigest()!=expected:
        raise SystemExit("Hash mismatch for "+path)
    print("OK",path)
