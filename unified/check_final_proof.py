#!/usr/bin/env python3
"""Fail-closed release gate; run in unified/ after the actual proof is built.

A successful auxiliary CI is not evidence that the final theorem exists.
The candidate must supply MalmquistProof.lean containing or importing the
definition MalmquistVD.EremenkoTarget and the theorem EremenkoProof.final.
This script appends an exact typed witness, runs the Lean kernel, and checks
the transitive axiom report for that witness. No missing theorem is replaced
by an assumption. Currently the required final source is absent.
"""
import pathlib
import re
import subprocess
import sys
import tempfile

root = pathlib.Path(__file__).resolve().parent
proof = root / "MalmquistProof.lean"
if not proof.is_file():
    sys.exit("NO-GO: actual final proof source MalmquistProof.lean is missing")

suffix = """
theorem _root_.MalmquistReleaseGate :
    MalmquistVD.EremenkoTarget := EremenkoProof.final

#print axioms MalmquistReleaseGate
"""
with tempfile.TemporaryDirectory(dir=root, prefix="release-check-") as directory:
    path = pathlib.Path(directory) / "FinalAudit.lean"
    path.write_text(proof.read_text() + "\n" + suffix)
    result = subprocess.run(
        ["lake", "env", "lean", str(path)],
        cwd=root, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT
    )
    print(result.stdout)
    if result.returncode:
        sys.exit("NO-GO: exact theorem did not compile")
    matches = re.findall(
        r"'MalmquistReleaseGate' depends on axioms: \[([^\]]*)\]",
        result.stdout, flags=re.MULTILINE
    )
    no_axioms = "'MalmquistReleaseGate' does not depend on any axioms" in result.stdout
    if len(matches) == 1:
        used = {a.strip() for a in matches[0].split(",") if a.strip()}
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not used <= allowed:
            sys.exit(f"NO-GO: nonstandard dependencies {used - allowed}")
    elif not no_axioms or matches:
        sys.exit("NO-GO: no unique axiom report for exact target")
print("PASS: exact formal target compiled with allowed axioms only.")
print("Still require source-statement equivalence and independent mathematical review.")
