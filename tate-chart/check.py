"""Compile in a clean directory and replay each mathematical module with leanchecker."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MODULES = (
    "Comparison Tate Legs Primitive Kernel Tilt LineBundle SchemeChange OneChart "
    "Marking Geometric Framed Moduli Observable PadicTest ThetaChange ChartTest"
).split()


def main():
    os.chdir(ROOT)
    packages = Path(os.environ.get("MATHLIB_PACKAGES", ROOT / ".lake/packages")).resolve()
    compiler = os.getenv("LEAN_BIN") or shutil.which("lean")
    if not compiler or not (packages / "mathlib/.lake/build/lib/lean").is_dir():
        raise SystemExit("Install Lean and the mathlib cache as described in README.md.")
    lean = Path(compiler).absolute()
    env = dict(os.environ, LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    rev = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"],
                                  text=True).strip()
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    if rev != MATHLIB or "version 4.36.0," not in version:
        raise SystemExit("Use the Lean and mathlib revisions pinned in this directory.")
    print(version, "\nmathlib", rev, flush=True)
    modules = MODULES + ["Audit"]
    sources = {m: (ROOT / (m + ".lean")).read_bytes() for m in modules}
    if set(ROOT.glob("*.lean")) != {ROOT / (m + ".lean") for m in modules}:
        raise SystemExit("Unexpected Lean source list.")
    for name in MODULES:
        if ("`" + name).encode() not in sources["Audit"]:
            raise SystemExit("Missing audit entry for " + name)
    with tempfile.TemporaryDirectory() as tmp:
        libs = sorted(packages.glob("*/.lake/build/lib/lean"))
        env["LEAN_PATH"] = os.pathsep.join([tmp, *map(str, libs)])
        for m, data in sources.items():
            filename = m + ".lean"
            Path(tmp, filename).write_bytes(data)
            print("Build", m, hashlib.sha256(data).hexdigest(), flush=True)
            cmd = [lean, "-j1", "-M", "7100", "-DautoImplicit=false", "-DwarningAsError=true"]
            if m != "Audit":
                cmd += ["-o", m + ".olean"]
            subprocess.run(cmd + [filename], cwd=tmp, env=env, check=True)
        for m in MODULES:
            subprocess.run([lean.with_name("leanchecker"), "--verbose", m],
                           cwd=tmp, env=env, check=True)
    if any((ROOT / (m + ".lean")).read_bytes() != data for m, data in sources.items()):
        raise SystemExit("Source changed during verification.")
    print("PASS  clean build, axiom audit and kernel replay of", len(MODULES), "modules")


if __name__ == "__main__":
    main()
