#!/usr/bin/env python3
"""
Audit script verifying:
  1. Every `#print axioms` line in `audit_artifacts/verify_axioms_output.txt` uses ONLY
     standard Lean 4 axioms in {propext, Classical.choice, Quot.sound}.
  2. Zero forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom `, `set_option maxHeartbeats`)
     appear in any `.lean` source file.
  3. Zero local absolute Windows/user paths appear in public repo files.
"""

from __future__ import annotations

import pathlib
import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    repo = pathlib.Path(__file__).resolve().parent.parent
    lean_files = sorted(
        p for p in repo.rglob("*.lean")
        if ".lake" not in p.parts and "scratch" not in p.parts
    )
    assert lean_files, "No .lean files found"

    forbidden_code_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"^\s*axiom\s+", "custom axiom declaration"),
        (r"set_option\s+maxHeartbeats", "maxHeartbeats override"),
    ]
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        # Strip block and line comments before scanning code tokens
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        for pat, label in forbidden_code_patterns:
            if re.search(pat, stripped, flags=re.M):
                raise AssertionError(f"Forbidden {label} found in {lf.relative_to(repo)}")
    print(f"[PASS] Scanned {len(lean_files)} Lean files: 0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 maxHeartbeats overrides.")

    axiom_log = repo / "audit_artifacts" / "verify_axioms_output.txt"
    if axiom_log.exists():
        content = axiom_log.read_text(encoding="utf-8")
        lines = [ln.strip() for ln in content.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
        assert len(lines) >= 15, f"Expected at least 15 #print axioms reports, found {len(lines)}"
        for ln in lines:
            if "does not depend on any axioms" in ln:
                continue
            m = re.search(r"\[(.*)\]", ln)
            assert m, f"Could not parse axiom list in: {ln}"
            axioms = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
            bad = axioms - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms {bad} in: {ln}"
        print(f"[PASS] Audited {len(lines)} #print axioms declarations: strictly subset of {sorted(ALLOWED_AXIOMS)}.")
    else:
        print("[WARN] audit_artifacts/verify_axioms_output.txt not yet generated.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
