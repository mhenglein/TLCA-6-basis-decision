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
TARGET = "SingleLinked1215Tally"


def run(*cmd, out):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(out))
    try:
        return subprocess.check_output(cmd, cwd=FORMAL, env=env, text=True)
    except subprocess.CalledProcessError as error:
        sys.stderr.write(error.output)
        raise


def build(name, out, seen, audit):
    if name in seen:
        return
    src = FORMAL if name.startswith("FrontierResearch") else HERE
    stem = Path(*name.split("."))
    path = src / stem.with_suffix(".lean")
    text = path.read_text()
    for dep in re.findall(r"^import ((?:FrontierResearch|SingleLinked1215)\S*)", text, re.M):
        build(dep, out, seen, audit)
    obj = out / stem.with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    report = run("lean", "-j1", f"--root={src}", "-o", obj, path, out=out)
    if src == HERE:
        if report.strip():
            raise RuntimeError(report)
        audit.extend(re.findall(r"^theorem (\w+)", text, re.M))
    seen.add(name)


def check(out):
    if (FORMAL / "lean-toolchain").read_text().strip() != "v4.33.1":
        raise RuntimeError("recheck the toolchain and imports")
    print(run("lean", "--version", out=out).strip(), flush=True)
    seen, audit = set(), []
    build(TARGET, out, seen, audit)
    print(f"Built {len(seen)} modules", flush=True)
    audit_file = out / "Audit.lean"
    audit_file.write_text(f"import {TARGET}\n" + "".join(
        f"#print axioms FrontierResearch.SingleLinked1215.{name}\n" for name in audit))
    actual = run("lean", "-j1", audit_file, out=out)
    if actual != (ROOT / "results/linked-axioms.txt").read_text():
        sys.stderr.write(actual)
        raise RuntimeError("axiom report differs")
    print(f"Matched the exact axiom lists for {len(audit)} theorems", flush=True)
    census_file = out / "Census.lean"
    census_file.write_text(f"import {TARGET}\n" + census.LEAN_CHECK)
    census.cross_check(run("lean", "-j1", census_file, out=out),
                       (ROOT / "results/linked-census.tsv").read_text())
    print("Matched all 1260 verdicts, C080 and the five guard controls", flush=True)
    prefix = Path(run("lean", "--print-prefix", out=out).strip())
    print(run(prefix / "bin/leanchecker", "--fresh", TARGET, out=out), end="")
    print(f"Kernel replay passed for {TARGET}")


if __name__ == "__main__":
    controls = subprocess.check_output(
        [sys.executable, "-B", HERE / "controls.py"], cwd=ROOT, text=True)
    if controls != (ROOT / "results/linked-controls.txt").read_text():
        raise RuntimeError("control results differ")
    print("Controls matched", flush=True)
    with TemporaryDirectory(prefix="TLCA-6-linked-1215-") as d:
        check(Path(d))
