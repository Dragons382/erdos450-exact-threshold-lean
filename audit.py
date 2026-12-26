#!/usr/bin/env python3
"""Run Lean in a specified Lake project; require exact named axiom audits."""
import argparse
import pathlib
import re
import subprocess
import sys
import time

NAMES = ["medium_period", "scan_full", "localCount_eq_scan", "violation_iff",
         "residueCap_spec", "answer_spec", "erdos_450"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def inspect(text, expected):
    reports = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        reports.setdefault(name, []).append({x.strip() for x in axioms.split(",") if x.strip()})
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        reports.setdefault(name, []).append(set())
    clean = [n for n in expected if len(reports.get(n, [])) == 1 and reports[n][0] <= ALLOWED]
    return clean, reports

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--project", required=True, type=pathlib.Path)
    p.add_argument("--source", required=True, type=pathlib.Path)
    p.add_argument("--log", required=True, type=pathlib.Path)
    p.add_argument("--upstream", action="store_true")
    p.add_argument("--timeout", type=int, default=180)
    a = p.parse_args()
    expected = ["Erdos450." + n for n in NAMES]
    opts = []
    if a.upstream:
        expected = ["Erdos450ExactV002." + n for n in NAMES] + ["Erdos450.erdos_450"]
        opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    cmd = ["lake", "env", "lean", *opts, str(a.source.expanduser().resolve())]
    start = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=a.project.expanduser().resolve(), stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=a.timeout)
        output, rc = r.stdout.decode(errors="replace"), r.returncode
    except subprocess.TimeoutExpired as e:
        output, rc = (e.stdout or b"").decode(errors="replace") + "\nAUDIT TIMEOUT\n", 124
    except OSError as e:
        output, rc = str(e), 127
    a.log.parent.mkdir(parents=True, exist_ok=True)
    a.log.write_text(output)
    print(output)
    clean, reports = inspect(output, expected)
    ok = rc == 0 and len(clean) == len(expected) and not re.search(r"\berror:|\bsorryAx\b", output)
    print(f"LEAN EXIT: {rc}\nCLEAN AXIOM AUDITS: {len(clean)}/{len(expected)}")
    print(f"ELAPSED: {time.monotonic()-start:.1f}s")
    for n in expected:
        print(("PASS" if n in clean else "FAIL") + "  " + n)
    label = "UPSTREAM EXACT THEOREM LOCAL AUDIT" if a.upstream else "ERDOS 450 EXACT THRESHOLD LOCAL AUDIT"
    print(("\033[92m" if ok else "\033[91m") + "="*48)
    print(label + (" PASSED" if ok else " NOT CERTIFIED"))
    print("NO INDEPENDENT VERIFICATION OR NOVELTY CLAIM")
    print("="*48 + "\033[0m")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
