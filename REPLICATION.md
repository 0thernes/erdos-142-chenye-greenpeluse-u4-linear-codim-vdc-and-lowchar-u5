# Replication Guide

## Prerequisites
- Lean 4 toolchain `leanprover/lean4:v4.36.0` (managed automatically by `elan` via `lean-toolchain`)
- Python 3.10+ (standard library only; zero third-party packages required)
- Optional: `tectonic` (or `pdflatex`) to recompile `paper/main.tex`

## Step-by-Step Verification

```bash
git clone https://github.com/0thernes/erdos-142-chenye-greenpeluse-u4-linear-codim-vdc-and-lowchar-u5.git
cd erdos-142-chenye-greenpeluse-u4-linear-codim-vdc-and-lowchar-u5

# 1. Full zero-Mathlib Lean 4.36.0 build (warnings are errors)
lake build Wave9Frontier Challenge Solution VerifyAxioms

# 2. Independent kernel re-verification
lake env leanchecker --fresh Wave9Frontier
lake env leanchecker --fresh Solution

# 3. Reproduce kernel axiom audit & verify forbidden-token cleanliness
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py

# 4. Run AST-audited zero-float, zero-ast.Div oracle + 5 negative tamper tests
python3 scripts/verify_wave9.py --tamper-test

# 5. Verify cryptographic SHA-256 manifest
sha256sum -c CHECKSUMS.sha256

# 6. Optional: rebuild paper PDF from source
tectonic paper/main.tex
```
