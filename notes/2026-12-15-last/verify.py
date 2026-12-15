"""Scoped check. Build just the import closure with the pinned Lean, one thread."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import samples


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORMAL = ROOT / "formal"
TARGET = "Last1215OneTarget"


def run(*cmd, out):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(out))
    try:
        return subprocess.check_output(cmd, cwd=FORMAL, env=env, text=True)
    except subprocess.CalledProcessError as error:
        sys.stderr.write(error.output[:1800])
        raise


SHARED = "notes/2026-12-15-arbitrary"
PIN = "1b7f567be2a2888453b7895c284a915205bdf98e"


def shared_sources(out):
    # The original pre-integration import names are pinned in main history.
    # Only read the named Lean sources, never a separate working checkout.
    if (ROOT / SHARED / "SingleArbitrary1215Index.lean").is_file():
        return ROOT / SHARED
    dest = out / SHARED
    dest.mkdir(parents=True)
    paths = subprocess.check_output(["git", "ls-tree", "--name-only", PIN + ":" + SHARED],
                                    cwd=ROOT, text=True).splitlines()
    for name in paths:
        if re.fullmatch(r"SingleArbitrary1215[A-Za-z]+[.]lean", name):
            content = subprocess.check_output(["git", "show", PIN + ":" + SHARED + "/" + name],
                                              cwd=ROOT)
            (dest / name).write_bytes(content)
    return dest


def collect(name, sources, shared):
    if name in sources:
        return
    src = FORMAL if name.startswith("FrontierResearch") else HERE
    if name.startswith("SingleArbitrary1215"):
        src = shared
    stem = Path(*name.split("."))
    path = src / stem.with_suffix(".lean")
    for dep in re.findall(r"^import ((?:FrontierResearch|Last1215|SingleArbitrary1215)\S*)",
                          path.read_text(), re.M):
        collect(dep, sources, shared)
    sources[name] = src, path


def build(sources, out):
    for name, (src, path) in sources.items():
        obj = out / Path(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        report = run("lean", "-j1", f"--root={src}", "-o", obj, path, out=out)
        if src == HERE and report.strip():
            raise RuntimeError(report)
    print(f"Built {len(sources)} modules", flush=True)


def axiom_lists(sources, out):
    paths = [path for src, path in sources.values() if src == HERE]
    if set(paths) != set(HERE.glob("Last1215*.lean")):
        raise RuntimeError("the target does not cover all scoped modules")
    audit = []
    for path in paths:
        text = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|opaque)\b", text):
            raise RuntimeError(f"untrusted proof construct in {path.name}")
        namespace = ""
        for line in text.splitlines():
            if line == "namespace Morph":
                namespace = "Morph."
            if line == "end Morph":
                namespace = ""
            if line.startswith("theorem "):
                audit.append(namespace + line.split()[1])
    if not audit or len(audit) != len(set(audit)):
        raise RuntimeError("empty or duplicate theorem names")
    audit_file = out / "Audit.lean"
    audit_file.write_text(f"import {TARGET}\n" + "".join(
        f"#print axioms FrontierResearch.Last1215.{name}\n" for name in audit))
    # A long list may be wrapped by the pretty printer.
    actual = re.sub(r",\n +", ", ", run("lean", "-j1", audit_file, out=out))
    names = [f"'FrontierResearch.Last1215.{name}'" for name in audit]
    if [line.split(" ", 1)[0] for line in actual.splitlines()] != names:
        raise RuntimeError("axiom report names differ from theorem names")
    for line in actual.splitlines():
        if line.endswith("does not depend on any axioms"):
            continue
        match = re.fullmatch(r"'.+' depends on axioms: \[([^\]]*)\]", line)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not match or not set(match[1].split(", ")).issubset(allowed):
            raise RuntimeError(line)
    return actual


def check(out):
    if (FORMAL / "lean-toolchain").read_text().strip() != "v4.33.1":
        raise RuntimeError("recheck the toolchain and imports")
    version = run("lean", "--version", out=out).strip()
    if "version 4.33.1," not in version:
        raise RuntimeError(version)
    print(version, flush=True)
    sources = {}
    shared = shared_sources(out)
    collect(TARGET, sources, shared)

    def relative(path):
        if shared == path.parent:
            return SHARED + "/" + path.name
        return str(path.relative_to(ROOT))

    digests = "".join(
        f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {relative(path)}\n"
        for _, path in sorted(sources.values(), key=lambda item: relative(item[1])))
    print("Lean manifest SHA256:", hashlib.sha256(digests.encode()).hexdigest(), flush=True)
    expected = (ROOT / "results/slot-last-manifest.txt").read_text()
    if digests != expected:
        raise RuntimeError("source manifest differs")
    build(sources, out)
    actual = axiom_lists(sources, out)
    if actual != (ROOT / "results/slot-last-axioms.txt").read_text():
        raise RuntimeError("axiom report differs")
    print(f"Matched the exact axiom lists for {len(actual.splitlines())} theorems", flush=True)
    sample_file = out / "Samples.lean"
    sample_file.write_text(f"import {TARGET}\n" + samples.PROBE)
    samples.check(run("lean", "-j1", sample_file, out=out))
    prefix = Path(run("lean", "--print-prefix", out=out).strip())
    print(run(prefix / "bin/leanchecker", "--fresh", "--verbose", TARGET, out=out), end="")
    print(f"Kernel replay passed for {TARGET}")


if __name__ == "__main__":
    report = subprocess.check_output(
        [sys.executable, "-B", HERE / "controls.py"], cwd=ROOT, text=True)
    if report != (ROOT / "results/slot-last-controls.txt").read_text():
        raise RuntimeError("literal controls differ")
    print(report, end="", flush=True)
    with TemporaryDirectory(prefix="TLCA-6-last-1215-") as d:
        check(Path(d))
