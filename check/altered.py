"""Run Lean on the altered files, each with one deliberate error. Lean must reject all of them.
Usage, from the root of the repository, after `lake build`: python check/altered.py"""
import pathlib, re, subprocess, sys
LEAN = sys.argv[1:] or ["lake", "env", "lean"]
FILES = sorted(f for f in pathlib.Path("lean").rglob("*.lean") if f.parent.name == "altered")
assert FILES
for f in FILES:
    r = subprocess.run([*LEAN, str(f)], capture_output=True, text=True, encoding="utf8", errors="replace")
    out = r.stdout + r.stderr; found = re.findall(r":(\d+):\d+: error", out)
    assert r.returncode != 0 and found and "unknown module" not in out and "unknown package" not in out, (str(f), out[:1500])
    print("rejected", f, "first error in line", found[0], flush=True)
print("all", len(FILES), "altered files rejected")
