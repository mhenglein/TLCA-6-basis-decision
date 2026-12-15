"""Scoped check. Build just the import closure with the pinned Lean, one thread."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import census


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORMAL = ROOT / "formal"
TARGET = "FrontierResearch.SingleLinked1215Net"


def run(*cmd, out):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(out))
    try:
        return subprocess.check_output(cmd, cwd=FORMAL, env=env, text=True)
    except subprocess.CalledProcessError as error:
        sys.stderr.write(error.output)
        raise


def collect(name, sources):
    if name in sources:
        return
    src = FORMAL
    stem = Path(*name.split("."))
    path = src / stem.with_suffix(".lean")
    for dep in re.findall(r"^import ((?:FrontierResearch|SingleLinked1215)\S*)",
                          path.read_text(), re.M):
        collect(dep, sources)
    sources[name] = src, path


def build(sources, out):
    for name, (src, path) in sources.items():
        obj = out / Path(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        report = run("lean", "-j1", f"--root={src}", "-o", obj, path, out=out)
        if name.startswith("FrontierResearch.SingleLinked1215") and report.strip():
            raise RuntimeError(report)
    print(f"Built {len(sources)} modules", flush=True)


def check_axioms(sources, out):
    paths = [path for _, path in sources.values() if path.stem.startswith("SingleLinked1215")]
    if set(paths) != set((FORMAL / "FrontierResearch").glob("SingleLinked1215?*.lean")):
        raise RuntimeError("the target does not cover all scoped modules")
    audit = []
    for path in paths:
        # Preserve qualified names such as Change.erased.
        audit.extend(re.findall(r"^theorem\s+(\S+)", path.read_text(), re.M))
    if not audit or len(audit) != len(set(audit)):
        raise RuntimeError("empty or duplicate theorem names")
    audit_file = out / "Audit.lean"
    audit_file.write_text(f"import {TARGET}\n" + "".join(
        f"#print axioms FrontierResearch.SingleLinked1215.{name}\n" for name in audit))
    actual = run("lean", "-j1", audit_file, out=out)
    names = [f"'FrontierResearch.SingleLinked1215.{name}'" for name in audit]
    if [line.split(" ", 1)[0] for line in actual.splitlines()] != names:
        raise RuntimeError("axiom report names differ from theorem names")
    if actual != (ROOT / "results/linked-axioms.txt").read_text():
        sys.stderr.write(actual)
        raise RuntimeError("axiom report differs")
    print(f"Matched the exact axiom lists for {len(audit)} theorems", flush=True)


def check(out):
    if (FORMAL / "lean-toolchain").read_text().strip() != "v4.33.1":
        raise RuntimeError("recheck the toolchain and imports")
    print(run("lean", "--version", out=out).strip(), flush=True)
    sources = {}
    collect(TARGET, sources)
    build(sources, out)
    check_axioms(sources, out)
    census_file = out / "Census.lean"
    census_file.write_text(f"import {TARGET}\n" + census.LEAN_CHECK)
    census.cross_check(run("lean", "-j1", census_file, out=out),
                       (ROOT / "results/linked-census.tsv").read_text())
    print("Matched all 1260 verdicts, C080 and the five guard controls", flush=True)
    prefix = Path(run("lean", "--print-prefix", out=out).strip())
    print(run(prefix / "bin/leanchecker", "--fresh", TARGET, out=out), end="")
    print(f"Kernel replay passed for {TARGET}")


if __name__ == "__main__":
    for name in ("controls", "net"):
        actual = subprocess.check_output(
            [sys.executable, "-B", HERE / f"{name}.py"], cwd=ROOT, text=True)
        if actual != (ROOT / f"results/linked-{name}.txt").read_text():
            raise RuntimeError(f"{name} results differ")
        print(f"{name} results matched", flush=True)
    with TemporaryDirectory(prefix="TLCA-6-linked-1215-") as d:
        check(Path(d))
