"""Run Lean on the files that print axioms. Only the standard axioms are allowed.
Usage, from the root of the repository, after `lake build`: python check/axioms.py"""
import re, subprocess
OK = {"propext", "Classical.choice", "Quot.sound"}; total = 0
for f in ['lean/DosArboles.lean', 'lean/Obstruction.lean', 'lean/Steps.lean', 'lean/Tercios2.lean', 'lean/hubs/Mt23/Axiomas.lean']:
    r = subprocess.run(["lake", "env", "lean", f], capture_output=True, text=True, encoding="utf8", errors="replace")
    assert r.returncode == 0, (f, r.stdout[:1500], r.stderr[:1500])
    want = len(re.findall(r"^#print axioms", open(f, encoding="utf8").read(), re.M))
    used = re.findall(r"depends on axioms: \[(.*?)\]", r.stdout, re.S); free = r.stdout.count("does not depend on any axioms")
    assert want and len(used) + free == want, (f, want, r.stdout[:1500])
    for u in used: assert {x.strip() for x in u.split(",")} <= OK, (f, u)
    total += want; print(f, want, "statements, standard axioms only", flush=True)
print("all", total, "statements")
