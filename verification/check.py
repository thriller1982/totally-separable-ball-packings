from pathlib import Path
import json
import re
import sys

lean = Path(__file__).resolve().parents[1] / "Lean"
def read(name):
    return (lean / (name + ".lean")).read_text(encoding="utf-8")

challenge, geometry, solution = map(read, ["Challenge", "Geometry", "Solution"])
def statement(text):
    return text.split("theorem counterexamples", 1)[1].split(":= by", 1)[0].strip()

for name in ["Audit", "Challenge", "Code", "Geometry", "Solution"]:
    assert read(name).startswith("module\n"), name
assert statement(challenge) == statement(solution)
model = challenge[challenge.index("public abbrev Space"):challenge.index("/-- The finite cube")].strip()
assert geometry[geometry.index("public abbrev Space"):geometry.index("@[expose] public def center")].strip() == model
assert challenge.count("sorry") == 1
for name in ["Code", "Geometry", "Solution"]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|Challenge)\b", read(name)), name

cfg = json.loads((lean / "comparator.json").read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert set(cfg["permitted_axioms"]) == allowed
assert cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution"
assert cfg["theorem_names"] == ["CubePacking.counterexamples"] and cfg["definition_names"] == []
print("Fixed definitions and statement match.")
if len(sys.argv) == 2:
    report = Path(sys.argv[1]).read_text(encoding="utf-8")
    expected = {"counterexamples", "code", "isolates_center", "cut_sequence", "measure_cube", "ratio"}
    found = re.findall(r"'CubePacking\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", report)
    assert {name for name, _ in found} == expected, report
    for name, axioms in found:
        assert {a.strip() for a in axioms.split(",")} <= allowed, name
    print("All six axiom lists passed.")
