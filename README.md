# Wave-9 Sovereign Zero-Mathlib Lean 4.36.0 Frontier Suite

**Order-4 Linear Tensor Rank, Exact Van der Corput Square Plateaus, Low-Characteristic $U^4/U^5(\mathbb{F}_2^n)$ Torsion Ceilings, Higher-Energy Linear Codimension, and Spectral D-Flow Duality**

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, Washington, USA
- **Toolchain:** Lean `v4.36.0` · **Zero Mathlib** · `autoImplicit = false` · `warningAsError = true`
- **Kernel Verification:** `0` `sorry` · `0` `admit` · `0` `native_decide` · `0` custom axioms · `0` `maxHeartbeats` overrides · `lake env leanchecker --fresh Wave9Frontier` & `Solution` exit `0`
- **Axiom Footprint:** Strictly within `[propext, Classical.choice, Quot.sound]` (see [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt))
- **Preprint:** [`paper/main.pdf`](paper/main.pdf) · Clean-room arXiv package: [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)

> **Honest Verification Boundary:** Erdős Problem #142 (\$10,000) remains **OPEN** worldwide. Nothing in this repository claims an unconditional solution to Erdős #142 or the $k = 4$ Kelley–Meka barrier. All unconditional finite-field, combinatorial, quadratic-ring, Paley SRG, and spectral theorems are proved from scratch in pure Lean 4.36.0; all conditional analytic reductions (Chen–Ye order-4 linear reverse-rank, Green–Peluse polynomial $U^4$ inverse, Leng–Milićević linear codimension) are explicitly labeled `REDUCTION_ONLY` and paired with machine-checked non-vacuity and necessity controls. This is an independent preprint and formalization artifact that has not undergone journal peer review.

---

## Five Zero-Overlap Pillars & 15 Palomar Contract Targets

| Pillar | Lean Module | Palomar Targets | Headline Verified Results |
| :--- | :--- | :--- | :--- |
| **Core** | [`Wave9Frontier/Core.lean`](Wave9Frontier/Core.lean) | Foundation | `finSumNat`/`finSumInt`, weighted Hölder (`all m ≥ 1`), `QuadInt D` (`QS2`, `QS5`), `QRat`, `FinAbGroup`, Bézout `extGcd`, `prime_exists_inv`, Euclid's lemma |
| **1. Chen–Ye Order-4 Linear Rank** | [`Wave9Frontier/ChenYeOrder4LinearRank.lean`](Wave9Frontier/ChenYeOrder4LinearRank.lean) | Targets 01–03 | Exact $\|U\|\cdot\|U^\perp\| = p^n$, zero-complex all-order bias identity, all-order dense multilinear variety & Lovett slice-tower bounds, order-4 Kronecker separation ($\operatorname{prk}=1$, $\operatorname{srank}\ge r$), $\mathbb{F}_2^5$ diagonal bias $16807/32768 > 1/2$, `REDUCTION_ONLY` Chen–Ye linear closure |
| **2. Green–Peluse $U^4$ & Low-Char $U^4/U^5(\mathbb{F}_2^n)$** | [`Wave9Frontier/GreenPeluseU4AndLowCharU5.lean`](Wave9Frontier/GreenPeluseU4AndLowCharU5.lean) | Targets 04–06 | Integer $U^2/U^3/U^4$ nonnegativity & derivative cascade, all-prime ($p \ge 5$) cubic integration $Q(x)=6^{-1}T(x,x,x)$, `REDUCTION_ONLY` Green–Peluse $U^4$ closure; **UNCONDITIONAL** all-$k$/all-$n$ bit-derivative law, Hamming phase tower, repeated-direction torsion refutations (`hexagon:2612.03159v2`), pure-kernel `QS2` ceilings on $\mathbb{F}_2^3$ ($40+28\sqrt{2}$) and all $32{,}768$ cubics on $\mathbb{F}_2^4$ ($136+96\sqrt{2}$ vs.\ $144+96\sqrt{2}$), all-$n$ linear decay $\le (7/8)^n$ |
| **3. Leng–Milićević Higher Energy & Linear Codim** | [`Wave9Frontier/LengMilicevicLinearCodimAndBSG.lean`](Wave9Frontier/LengMilicevicLinearCodimAndBSG.lean) | Targets 07–09 | All-$m$ higher-energy sumset duality $(|A||B|)^m \le |A+B|^{m-1} E_m$, tightly controlled energy core capture ($E_m \le 2 E_m^{\mathrm{pop}}(T)$), odd-group 3-AP moment bound $T_3^m \le |A_1|^{m-1} E_m$, linear vs.\ quadratic codimension dominance (`O(r) < O(r^2)`) |
| **4. Fan–Lott Van der Corput Squares & Paley SRG** | [`Wave9Frontier/FanLottVanDerCorputSquares.lean`](Wave9Frontier/FanLottVanDerCorputSquares.lean) | Targets 10–12 | All-Paley-prime SRG identity $(2A_p+I)^2 = pI + (p-1)J$ & sharp $|S|^2 \le p$ via integer Cauchy–Schwarz; **EXACT ZERO-GAP PLATEAU** $\gamma_{\mathrm{vdC}}(1)=1/2$ and $\gamma_{\mathrm{vdC}}(2)=\gamma_{\mathrm{vdC}}(3)=\gamma_{\mathrm{vdC}}(4)=1/\sqrt{5}$ via global `QS5` SOS factorization + single-point $\theta=2/5$ dual; all-Paley-prime dual $\gamma_{\mathrm{vdC}}(p-1) \ge 1/\sqrt{p}$; sharp break $\gamma_{\mathrm{vdC}}(5) \le 1/3 < 1/\sqrt{5}$ (Pythagorean 3-clique $\{0,16,25\}$); minimal Euler-brick 4-clique $\gamma_{\mathrm{vdC}}(697) \le 1/4$ |
| **5. Collatz–Wielandt & D-Flow Orbit Crowns** | [`Wave9Frontier/DflowAndSpectralDualityCrowns.lean`](Wave9Frontier/DflowAndSpectralDualityCrowns.lean) | Targets 13–15 | Universal rational Collatz–Wielandt lower/upper Perron envelopes, transfer-operator additive budget, D-flow scale monotonicity, **UNCONDITIONAL** all-prime orbit direction-sparsity transfer ($D|E|<p-1 \implies \exists c\neq 0,\ cE \cap [1..D]=\emptyset$), constructive alteration retention gate |

---

## Independent Verification & Replication

```bash
# 1. Build all modules (Lean v4.36.0, zero Mathlib, warningAsError = true)
lake build Wave9Frontier Challenge Solution VerifyAxioms

# 2. Independent kernel re-verification
lake env leanchecker --fresh Wave9Frontier
lake env leanchecker --fresh Solution

# 3. Kernel axiom audit & forbidden-token scan
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py

# 4. Independent AST-audited zero-float, zero-ast.Div oracle + negative tamper tests
python3 scripts/verify_wave9.py --tamper-test
```

See [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), [`LIMITATIONS.md`](LIMITATIONS.md), and [`REPLICATION.md`](REPLICATION.md) for the complete verification ledger and SHA-256 integrity manifest ([`CHECKSUMS.sha256`](CHECKSUMS.sha256)).

## Licensing & Citation

- Code & Lean proofs: Apache-2.0 ([`LICENSE`](LICENSE))
- Preprint & documentation: CC-BY-4.0 ([`LICENSE-DOCS`](LICENSE-DOCS))
- Machine-readable citation metadata: [`CITATION.cff`](CITATION.cff)
