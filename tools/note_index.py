"""Refresh the research note indexes, or pass --check to detect stale pages."""
import argparse
from pathlib import Path

NOTES = Path(__file__).resolve().parents[1] / "notes"


def title(path):
    first = path.read_text(encoding="utf-8").splitlines()[0]
    if not first.startswith("# "):
        raise ValueError(f"Missing title in {path}")
    return first[2:].strip()


def entries(files, base):
    for path in sorted(files, key=lambda p: p.name):
        yield f"* [`{path.stem}`]({path.relative_to(base).as_posix()}) — {title(path)}"


def pages():
    files = []
    for folder in sorted(NOTES.iterdir()):
        if not folder.is_dir() or folder.name.startswith("."):
            continue
        readme = folder / "README.md"
        notes = [p for p in folder.glob("*.md") if p != readme]
        files.extend(notes)
        yield readme, [f"# {title(readme)}", "",
                       "[All topics](../README.md) · [Alphabetical index](../INDEX.md)", "",
                       *entries(notes, folder)]
    yield NOTES / "INDEX.md", ["# Research notes by filename", "",
                               "[All topics](README.md) · [Research log](LOG.md)", "",
                               "Search for a filename from an earlier revision or a source comment.", "",
                               *entries(files, NOTES)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    stale = []
    for path, lines in pages():
        text = "\n".join(lines) + "\n"
        if path.exists() and path.read_text(encoding="utf-8") == text:
            continue
        if args.check:
            stale.append(path.relative_to(NOTES.parent).as_posix())
        else:
            path.write_text(text, encoding="utf-8")
    if stale:
        raise SystemExit("Stale indexes in " + ", ".join(stale))


if __name__ == "__main__":
    main()
