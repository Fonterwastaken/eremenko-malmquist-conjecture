#!/usr/bin/env python3
"""Fail-closed release gate; run in unified/ after the actual proof is built.

A successful auxiliary CI is not evidence that the final theorem exists.
The candidate must supply MalmquistProof.lean containing or importing the
theorem EremenkoProof.final, importing the canonical CombinedBridges module.
This script compiles it, then independently imports the canonical target and
proof and checks an exact typed witness. It runs the Lean kernel and checks
the transitive axiom report for that witness. No missing theorem is replaced
by an assumption. Currently the required final source is absent.
"""
import os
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
import CombinedBridges
import MalmquistProof

theorem _root_.MalmquistReleaseGate :
    MalmquistVD.EremenkoTarget := EremenkoProof.final

#print axioms MalmquistReleaseGate
"""
for module in ("CombinedBridges", "MalmquistCorePort"):
    if not (root / f"{module}.olean").is_file():
        sys.exit(f"NO-GO: missing compiled canonical dependency {module}.olean")

env = os.environ.copy()
env["LEAN_PATH"] = str(root) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
build = subprocess.run(
    ["lake", "env", "lean", "-o", "MalmquistProof.olean", str(proof)],
    cwd=root, env=env, text=True, stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT
)
print(build.stdout)
if build.returncode:
    sys.exit("NO-GO: final proof module did not compile")
with tempfile.TemporaryDirectory(dir=root, prefix="release-check-") as directory:
    path = pathlib.Path(directory) / "FinalAudit.lean"
    path.write_text(suffix)
    result = subprocess.run(
        ["lake", "env", "lean", str(path)],
        cwd=root, env=env, text=True, stdout=subprocess.PIPE,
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
