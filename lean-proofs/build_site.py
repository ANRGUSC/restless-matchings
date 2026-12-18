"""Render the edition-bound Proof Rosetta and bundle both manuscript editions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("renderer", type=Path)
parser.add_argument("--published-pdfs", type=Path)
options, atlas_args = parser.parse_known_args()
renderer = options.renderer.resolve() / "build-proof-atlas"
project = json.loads((root / "project.json").read_bytes())
if any(w.get("closure", {}).get("package") == ".native-atlas" for w in project["work"].values()):
    subprocess.run([sys.executable, str(root / "solver-audit/atlas_package.py")], check=True)
# Preserve this edition's pinned renderer and local checkout while updating its display name.
with TemporaryDirectory() as temp:
    branded = Path(temp) / renderer.name
    shutil.copytree(renderer, branded)
    templates = (
        "assets/explorer.html", "assets/explorer.js", "references/author-guide.md",
        "scripts/atlas.py", "scripts/review_web.py",
    )
    for template in templates:
        path = branded / template
        path.write_text(path.read_text(encoding="utf-8").replace("Proof Atlas", "Proof Rosetta"), encoding="utf-8")
    subprocess.run([sys.executable, str(branded / "scripts/atlas.py"), "build", str(root), *atlas_args], check=True)
short = project["short_pdf"]
source = root / short["path"]
if sha256(source.read_bytes()).hexdigest() != short["sha256"]:
    raise ValueError("Short PDF differs from the recorded manuscript edition")
dist = root / "dist"
shutil.copyfile(source, dist / "short.pdf")
if options.published_pdfs:
    latest = dist / "latest"
    latest.mkdir(exist_ok=True)
    for name in ("short", "long"):
        shutil.copyfile(options.published_pdfs / f"restless-matchings-{name}.pdf", latest / f"{name}.pdf")
    shutil.copyfile(root.parent / "output/pdf/restless-matchings-tutorial.pdf", latest / "tutorial.pdf")
for page in ("index.html", "proofs/index.html", "progress.html"):
    path = dist / page
    html = path.read_text(encoding="utf-8")
    link = '<a href="manuscript.pdf">Manuscript PDF</a>'
    if link not in html:
        raise ValueError(f"Missing manuscript link in {page}")
    editions = '<a href="manuscript.pdf">Long PDF</a> · <a href="short.pdf">Short PDF</a>'
    if options.published_pdfs:
        editions += ('</p><p>Latest build · <a href="latest/long.pdf">Long PDF</a> · '
                     '<a href="latest/short.pdf">Short PDF</a> · '
                     '<a href="latest/tutorial.pdf">Mathematical tutorial (PDF)</a>')
    html = html.replace(link, editions)
    path.write_text(html, encoding="utf-8")

if options.published_pdfs:
    from detailed import publish
    publish(dist)
