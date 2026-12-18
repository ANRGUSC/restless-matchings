"""Publish the pinned cLEANsheet reports alongside the existing Proof Rosetta."""
import json
from html import escape
from pathlib import Path
import re
import shutil
import sys


ROOT = Path(__file__).resolve().parent
TOOL = "https://github.com/ANRGUSC/cLEANsheet/tree/ddde433e8c40a4227cffee9fcb09b259d2657885"
REPO = "https://github.com/ANRGUSC/restless-matchings"


def prose(text):
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", escape(text))


def package(key, title, context, destination):
    for name in (f"{key}-static.json", f"{key}-kernel.json", f"{key}-scorecard.md"):
        shutil.copyfile(ROOT / name, destination / name)
    static = json.loads((ROOT / f"{key}-static.json").read_bytes())
    report = static["report"]
    kernel = json.loads((ROOT / f"{key}-kernel.json").read_bytes())
    target = report["target"]
    for field in ("owner", "repo", "commitSha", "subdir"):
        if target[field] != kernel["target"][field]:
            raise ValueError(f"Mismatched {field} in {key} reports")
    summary = report["summary"]
    ax = kernel["axioms"]
    build = kernel["build"]
    if not build["passed"]:
        outcome = "Build stopped before the axiom check"
    elif ax["clean"] and ax["checkedTheorems"] > 0:
        outcome = f'Build passed · Axiom check passed on {ax["checkedTheorems"]:,} theorem declarations'
    else:
        outcome = "Build passed · Axiom check did not establish a clean result"
    revision = target["commitSha"]
    source = f'{REPO}/tree/{revision}/{target["subdir"]}'
    rows = []
    for category in report["categories"]:
        findings = "".join(f'<li>{prose(f["message"])}</li>' for f in category["findings"])
        details = f'<ul>{findings}</ul>' if findings else ""
        rows.append(f'<tr><th scope="row">{escape(category["title"])}{details}</th>'
                    f'<td>{escape(category["status"])}</td></tr>')
    fix = "".join(f'<li><strong>{prose(it["title"])}</strong> {prose(it["summary"])}</li>'
                  for it in report["remediation"])
    error = build.get("errorSummary") or ax.get("error")
    diagnostic = f'<details><summary>Verifier diagnostic</summary><pre>{escape(error)}</pre></details>' if error else ""
    axioms = ""
    if ax["checkedTheorems"]:
        names = ", ".join(f"<code>{escape(name)}</code>" for name in ax["standardAxiomsUsed"])
        axioms = f'<p>{ax["targetModulesCount"]:,} modules audited. Standard axioms used: {names or "none"}.</p>'
        if ax["nonstandardAxiomsDetected"]:
            extra = ", ".join(escape(name) for name in ax["nonstandardAxiomsDetected"])
            axioms += f"<p>Nonstandard axioms detected: {extra}.</p>"
    gate = static["preGate"]
    gate_note = " ".join(gate["reasons"]) if not gate["eligible"] else "Eligible for the public runner pool."
    return f"""
<section id="{key}"><h2>{title}</h2>
<p><a href="{source}"><code>{escape(target["subdir"])}</code></a> · {escape(summary["leanToolchain"])}</p>
<h3>{escape(summary["badgeLabel"])}</h3>
<p>{summary["ownedLeanFiles"]:,} Lean files · {summary["ownedLoc"]:,} lines ·
{summary["theoremCount"]:,} theorem and lemma declarations counted by the source scanner</p>
<h3>Local kernel run</h3><p><strong>{outcome}</strong></p>
{axioms}<p>{context}</p>{diagnostic}
<p class="small">Public verification eligibility · {escape(gate_note)}</p>
<details {'open' if key == 'paper' else ''}><summary>Static findings by category</summary>
<table><thead><tr><th scope="col">Category and findings</th><th scope="col">Result</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></details>
<details><summary>cLEANsheet’s suggested changes</summary><ul>{fix}</ul></details>
<p class="links"><a href="{key}-scorecard.md" download>Download scorecard (Markdown)</a>
<a href="{key}-static.json">Static report JSON</a>
<a href="{key}-kernel.json">Kernel report JSON</a>
<a href="{escape(target["permalink"], quote=True)}">Open in cLEANsheet</a></p></section>"""


def publish(dist):
    dest = dist / "cleansheet"
    dest.mkdir(parents=True, exist_ok=True)
    current = []
    for key, label in (("paper", "Full proof tree"), ("solver", "Native solver")):
        for suffix in ("json", "md"):
            name = f"{key}-current.{suffix}"
            shutil.copyfile(ROOT / name, dest / name)
        result = json.loads((dest / f"{key}-current.json").read_bytes())
        scan = result["report"]
        commit = scan["target"]["commitSha"]
        summary = scan["summary"]
        markdown = (dest / f"{key}-current.md").read_text().splitlines()[0]
        alt, image, link = re.fullmatch(r"\[!\[([^]]+)\]\(([^)]+)\)\]\(([^)]+)\)", markdown).groups()
        assert link == scan["target"]["permalink"] and summary["tier"] in alt
        badge = f'<a href="{escape(link)}"><img alt="{escape(alt)}" src="{escape(image)}"></a>'
        if key == "paper":
            main_badge = badge
        current.append(f'<h3>{label} · {escape(summary["badgeLabel"])}</h3><p>{badge} '
                       f'<a href="{REPO}/commit/{commit}">{commit[:7]}</a> · '
                       f'{summary["ownedLeanFiles"]} Lean files · {summary["ownedLoc"]:,} lines · '
                       f'<a href="{key}-current.json">Audit JSON</a> · '
                       f'<a href="{REPO}/blob/main/cleansheet/{key}-current.md">Scorecard</a></p>')
        for reason in result["preGate"]["reasons"]:
            current.append(f'<p>{escape(reason)}</p>')
    paper = package("paper", "Full proof tree",
                    "The static scan includes the nested solver. The kernel run builds the main "
                    "package’s default Lake target using a read-only cache of the nine dependencies "
                    "pinned in its manifest. The count above includes supporting lemmas. "
                    "The <a href='../progress.html'>Proof Rosetta dashboard</a> tracks the paper’s "
                    "13 stated results individually.", dest)
    solver = package("solver", "Native solver package",
                     "This run targets <code>SolverAudit</code> in the checked-in subdirectory. "
                     "The package’s preparation script generates its manifest. Without that step, "
                     "Lake tried to fetch Mathlib inside the offline container. "
                     "The paper’s <a href='../proofs/index.html'>Proof Rosetta</a> separately checks "
                     "the prepared solver package used by Theorems 2 and 3.", dest)
    report = json.loads((dest / "paper-static.json").read_bytes())["report"]
    sha = report["target"]["commitSha"]
    html = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>cLEANsheet report · Learning Restless Matchings</title>
<link rel="stylesheet" href="report.css"></head><body><main>
<nav aria-label="Project"><a href="../">Proof Rosetta</a><a href="../progress.html">Proof dashboard</a></nav>
<h1>cLEANsheet report</h1><p class="subtitle">Learning Restless Matchings</p>
<h2>Detailed proof edition</h2>
<p>Static source audit using <a href="https://github.com/ANRGUSC/cLEANsheet/tree/2c618f7c8ae7b837310927f8d2aa5b9922ee0917">cLEANsheet 2.11.0</a>.
The grade covers source hygiene. The kernel records below apply only to the earlier revision.</p>
{"".join(current)}
<h2>Archived checks</h2>
<p>Audited {report['generatedAt'][:10]} · <a href="{REPO}/commit/{sha}">Source {sha[:7]}</a>
 · <a href="{TOOL}">cLEANsheet {report['toolVersion']}</a></p>
<p>Static Gold is the highest source-hygiene grade. cLEANsheet labels the local Docker checks
“Self-Reported Dynamic Result.” A Verified Gold badge requires a successful attested run.</p>
<nav aria-label="Report sections"><a href="#paper">Full proof tree</a><a href="#solver">Native solver package</a></nav>
{paper}{solver}</main></body></html>"""
    (dest / "index.html").write_text(html, encoding="utf-8")
    shutil.copyfile(ROOT / "report.css", dest / "report.css")
    for page in ("index.html", "proofs/index.html", "progress.html"):
        path = dist / page
        text = path.read_text(encoding="utf-8")
        if main_badge not in text:
            text = text.replace('<aside class="badge-note"', '<p>' + main_badge +
                            ' <a href="cleansheet/">Static audit of the detailed edition</a></p><aside class="badge-note"')
        link = '<a href="cleansheet/">cLEANsheet report</a>'
        if link in text:
            path.write_text(text, encoding="utf-8")
            continue
        start = text.index('<nav aria-label="Project">')
        end = text.index("</nav>", start)
        path.write_text(text[:end] + " " + link + text[end:], encoding="utf-8")


if __name__ == "__main__":
    publish(Path(sys.argv[1]))
