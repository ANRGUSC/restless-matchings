"""Render the edition-bound Proof Atlas and bundle both manuscript editions."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
atlas = Path(sys.argv[1]).resolve() / "build-proof-atlas" / "scripts" / "atlas.py"
subprocess.run([sys.executable, str(atlas), "build", str(root), *sys.argv[2:]], check=True)
project = json.loads((root / "project.json").read_bytes())
short = project["short_pdf"]
source = root / short["path"]
if sha256(source.read_bytes()).hexdigest() != short["sha256"]:
    raise ValueError("Short PDF differs from the recorded manuscript edition")
dist = root / "dist"
shutil.copyfile(source, dist / "short.pdf")
for page in ("index.html", "proofs/index.html", "progress.html"):
    path = dist / page
    html = path.read_text(encoding="utf-8")
    link = '<a href="manuscript.pdf">Manuscript PDF</a>'
    if link not in html:
        raise ValueError(f"Missing manuscript link in {page}")
    html = html.replace(link, '<a href="manuscript.pdf">Long PDF</a> · <a href="short.pdf">Short PDF</a>')
    path.write_text(html, encoding="utf-8")
