"""Typeset all five articles in sequence, using the same inputs in a checkout or ZIP."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
SOURCES = sorted(HERE.glob("*.tex"))
EPOCH = "1797120000"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="use cached Tectonic inputs only")
    parser.add_argument("--out", type=Path, default=HERE.parent / "output")
    args = parser.parse_args()
    version = subprocess.check_output(["tectonic", "--version"], text=True).strip()
    if not version.endswith(" 0.17.0"):
        raise SystemExit(f"Use Tectonic 0.17.0 for this edition. Found {version}.")
    pdf = args.out.resolve() / "pdf"
    pdf.mkdir(parents=True, exist_ok=True)
    # Empty build directory so a local auxiliary or style file cannot affect the PDFs.
    with tempfile.TemporaryDirectory(prefix="TLCA-6-articles-") as folder:
        stage = Path(folder)
        for source in SOURCES:
            shutil.copyfile(source, stage / source.name)
            command = ["tectonic", "--keep-logs"]
            if args.cached:
                command.append("--only-cached")
            subprocess.run([*command, source.name], cwd=stage, check=True,
                           env={**os.environ, "SOURCE_DATE_EPOCH": EPOCH, "TZ": "UTC"})
            log = (stage / source.with_suffix(".log").name).read_text(errors="replace")
            for marker in ("Overfull", "Missing character:", "undefined references",
                           "undefined citations", "multiply defined", "LaTeX Error"):
                if marker in log:
                    raise SystemExit(f"{source.name} has a typesetting problem ({marker})")
        for source in SOURCES:
            target = source.with_suffix(".pdf").name
            shutil.copyfile(stage / target, pdf / target)
    archive = pdf.parent / "TLCA-6-LaTeX.zip"
    with ZipFile(archive, "w") as package:
        for path in [HERE / "README.md", HERE / "build.py", *SOURCES]:
            info = ZipInfo("TLCA-6-LaTeX/" + path.name, date_time=(2026, 12, 13, 0, 0, 0))
            info.external_attr = 0o100644 << 16
            package.writestr(info, path.read_bytes())
    print(f"Built {len(SOURCES)} articles and {archive}")


if __name__ == "__main__":
    main()
