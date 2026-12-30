"""Add the new edition to the pinned Folio without changing any signed inputs."""
import json
import re
import shutil
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent
SRC = "https://github.com/ANRGUSC/restless-matchings/blob/main/"
SKETCH = {
    "lem:estimate": "Count departures from each origin during its consecutive training block. Control the random count from below, then bound deviations for every subset of destinations. A nearest feasible projection at most doubles the row error.",
    "lem:tensor": "Expand the difference of two powers one step at a time. Contraction makes earlier errors decay geometrically. Next change one selected edge at a time in the product law and add those changes.",
    "lem:span": "Run a virtual policy from the other initial label and couple the observations. Once a pair agrees it can stay together. Sum the expected losses before agreement, then take a vanishing-discount limit.",
    "lem:biaspert": "Change one marginal of the next observation while holding the rest fixed. Only the range of the bias in that coordinate matters. Add the coordinate costs and the immediate reward error.",
    "lem:transfer": "Use the fitted policy in the true model. Bound its one-step Bellman error, sum over time and cancel successive bias terms. A second comparison controls the difference in optimal gains.",
    "thm:main": "Pay for the cyclic training cover, then condition on the training data. On the confidence event apply policy transfer from the resulting label. On failure charge the largest possible loss. Balance the two leading costs by choosing the block length.",
    "cor:finite": "Freeze predictions at a finite observation age. Geometric mixing bounds the error on older labels. Add that error to the model-fitting error before applying the transfer argument.",
    "lem:gmsthreshold": "Compare the value of waiting different numbers of slots at a fixed activation price. The redraw law moves a stale prediction toward its stationary value, allowing a threshold description.",
    "thm:gmsmatching": "Keep the designated successful edges and extend the eligible set greedily to a maximal matching. Charge a blocked edge to an occupied endpoint. Balanced prices control the sum of these charges.",
    "lem:certificate": "First compare the benchmark between the true and fitted models. Then transfer the potential inequality for the scheduling rule. Summing cancels the intermediate potentials and leaves an endpoint cost.",
    "prop:character": "Compare off-diagonal probabilities in each column. Under redraw they are the same for every other origin. Recover the common redraw mass by summing the column values and use row sums for the diagonals.",
    "thm:redraw": "Fit a feasible redraw model after the cyclic cover. Compute prices and thresholds, account for initialization, then apply certificate transfer. Balance exploration, sampling error, age truncation and numerical precision.",
    "prop:planning": "Average each one-step comparison over the same randomized action at a fixed label. Sum the resulting policy inequalities. The planner shortfall enters once per deployment slot.",
}


def publish(dist):
    guide = (ROOT.parent / "wiopt2027/PROOF-AUDIT.md").read_text()
    # The guide lists WiOpt first. The reader links to the long edition.
    rows = re.findall(r"^\| \d+ \| (\d+) \| \[([^]]+)\]\((proofs/[^)]+)\)", guide, re.M)
    claims = json.loads((ROOT / "reader.json").read_text())["claims"]
    assert len(rows) == len(claims) == len(SKETCH)
    edition = {}
    for (page, title, path), (key, claim) in zip(rows, claims.items()):
        assert title.split(" · ")[0] == claim["reference"]
        assert (ROOT.parent / "wiopt2027" / path).is_file()
        module = {"lem:estimate": "SharpEstimation", "thm:main": "SharpRegret",
                  "prop:planning": "RandomizedPlanning"}.get(key)
        edition[key] = dict(page=int(page), sketch=SKETCH[key], module=module,
                            source=SRC+"wiopt2027/"+path)
    shutil.copytree(ROOT / "demo", dist / "demo", dirs_exist_ok=True)
    for name in ("index.html", "proofs/index.html", "progress.html"):
        file = dist / name
        html = file.read_text()
        html = html.replace('Bhaskar Krishnamachari. <cite>', 'Bhaskar Krishnamachari and Mevan Wijewardena. <cite>')
        html = html.replace('corrected long edition 29 November 2026', 'detailed proof edition')
        html = html.replace('Bhaskar Krishnamachari &middot; WiOpt 2027 manuscript, corrected long edition',
                            'Bhaskar Krishnamachari and Mevan Wijewardena &middot; Detailed proof edition')
        html = html.replace('<a href="manuscript.pdf">Long PDF</a> · <a href="short.pdf">Short PDF</a></p><p>Latest build · ', '')
        html = html.replace('</nav>', '<a href="demo/">Simulator</a></nav>', 1)
        if name != "progress.html":
            for key, info in edition.items():
                anchor = f'href="proofs/index.html#/claim/{quote(key)}"><small>'
                assert anchor in html
                html = html.replace(anchor, anchor + f'p. {info["page"]} · ')
            html = html.replace('<section class="feature">', f"""
<section style="background:#e6f1ef;color:#153d40;padding:1.1em;margin:1em 0">
<strong><a href="demo/">Try the scheduling simulator →</a></strong>
<p>Two users, three channels and 32 trials. Change persistence and compare CCM-BPM with myopic scheduling and round robin.</p>
<strong>Sharper bounds in the detailed edition</strong>
<p><a href="latest/long.pdf#page=6">Lemma 1</a> uses 16 for the sample threshold and 4 for the radius.
<a href="latest/long.pdf#page=14">Theorem 1</a> carries the factor 8 into regret.
Read the Lean proofs for <a href="{SRC}lean-proofs/Proofs/SharpEstimation.lean">estimation</a> and
<a href="{SRC}lean-proofs/Proofs/SharpRegret.lean">regret</a>.</p>
<small>The badges on the 13 claims refer to the <a href="manuscript.pdf">archived edition</a>.
<a href="latest/long.pdf#page=33">Proposition 2</a> also covers stationary randomized policies.
See its <a href="{SRC}lean-proofs/Statements/RandomizedPlanning.lean">statement</a> and
<a href="{SRC}lean-proofs/Proofs/RandomizedPlanning.lean">Lean proof</a>.
These extensions build alongside the archived results. <a href="{SRC}wiopt2027/PROOF-AUDIT.md">See the comparison</a>.</small>
</section><section class="feature">""")
        file.write_text(html)
    script = dist / "explorer.js"
    js = script.read_text()
    start = '  const v=c.verification;'
    assert start in js
    js = js.replace(start, '''  const detail=edition[c.id];
  if(detail){
    const p=el("p","Detailed edition · ");
    p.append(link("Page "+detail.page,"latest/long.pdf#page="+detail.page)," · ",link("Proof source",detail.source));
    if(detail.module) p.append(" · ",link(detail.module==="RandomizedPlanning"?"Randomized Lean proof":"Sharper Lean proof",source+"Proofs/"+detail.module+".lean"),
      " · ",link("Statement",source+"Statements/"+detail.module+".lean"));
    pane.append(p,el("small","Claim badges and original Lean view refer to the archived edition."));
  }
''' + start, 1)
    js = js.replace('rich(c.sketch ||', 'rich(detail?.sketch || c.sketch ||')
    js = js.replace('const url="manuscript.pdf"', 'const url=detail?"latest/long.pdf#page="+detail.page:"manuscript.pdf"')
    js = js.replace('"Open PDF at page "+c.page','"Open PDF at page "+(detail?.page || c.page)')
    js = js.replace('"Paper passage, page "+c.page','"Paper passage, page "+(detail?.page || c.page)')
    js = js.replace('"Verbatim TeX · "', '"Archived TeX · "').replace('"Differences from the paper"', '"Comparison with the archived paper"')
    script.write_text(js.replace('"use strict";','"use strict";\nconst edition='+json.dumps(edition)+';\nconst source="'+SRC+'lean-proofs/";'))
