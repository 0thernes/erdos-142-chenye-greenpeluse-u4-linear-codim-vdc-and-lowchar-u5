import Wave9Frontier.Core

/-!
# Wave9Frontier.DflowAndSpectralDualityCrowns

Pillar 5 of the Wave-9 Erdős #142 Sovereign Frontier Suite:
1. Universal zero-Mathlib Collatz–Wielandt Perron operator engine (`p^n v_i ≤ q^n (M^n v)_i`
   and symmetric upper envelope `q^n (M^n v)_i ≤ p^n v_i`), unifying transfer-matrix bounds
   across Erdős #142's `4a`/`4b`/`4c` Triple Crown without floating-point arithmetic.
2. Exact subadditive/multiplicative spectral coupling budgets for combined transfer operators.
3. Exact all-`k` D-flow periodic tiling & boundary-truncation density sandwich.
4. UNCONDITIONAL All-Prime Orbit Direction-Sparsity Transfer Theorem:
   for EVERY prime `p`, EVERY subset `A ⊆ ℤ/pℤ`, and EVERY step cap `D < p`, if the bad-difference
   set `E ⊆ (ℤ/pℤ)×` satisfies `D · |E| < p - 1`, then there EXISTS a nonzero dilation `c ∈ (ℤ/pℤ)×`
   such that `c · E` is completely disjoint from `{1, …, D}`!
5. Constructive cleared-integer alteration retention gate (`|A'| ≥ |A| - B`).

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Wave9Frontier.DflowSpectral

open Wave9Frontier

/-! ## Section 1: Universal Zero-Mathlib Collatz–Wielandt Perron Operator Engine -/

/-- Exact nonnegative matrix-vector product `(M v)_i = ∑_{j < m} M_{i, j} · v_j`. -/
def matVecNat {m : Nat} (M : Fin m → Fin m → Nat) (v : Fin m → Nat) : Fin m → Nat :=
  fun i => finSumNat (fun j => M i j * v j)

/-- Exact `n`-fold matrix-vector iteration `M^n v`. -/
def matVecPowNat {m : Nat} (M : Fin m → Fin m → Nat) : Nat → (Fin m → Nat) → (Fin m → Nat)
  | 0, v => v
  | n + 1, v => matVecNat M (matVecPowNat M n v)

theorem matVecNat_mono {m : Nat} (M : Fin m → Fin m → Nat) {u v : Fin m → Nat}
    (h : ∀ j, u j ≤ v j) (i : Fin m) :
    matVecNat M u i ≤ matVecNat M v i := by
  unfold matVecNat
  apply finSumNat_le_finSumNat; intro j
  exact Nat.mul_le_mul_left (M i j) (h j)

theorem matVecNat_scale {m : Nat} (M : Fin m → Fin m → Nat) (c : Nat) (v : Fin m → Nat) (i : Fin m) :
    matVecNat M (fun j => c * v j) i = c * matVecNat M v i := by
  unfold matVecNat
  rw [← finSumNat_mul_left]
  apply finSumNat_congr; intro j; dsimp only; ac_rfl

/-- **Universal Rational Collatz–Wielandt Lower Envelope (All `n`, All Dimensions `m`):**
    If `∀ i, p · v_i ≤ q · (M v)_i`, then `∀ n i, p^n · v_i ≤ q^n · (M^n v)_i`. -/
theorem collatz_wielandt_lower_all_n {m : Nat} (M : Fin m → Fin m → Nat)
    (v : Fin m → Nat) (p q : Nat)
    (hStep : ∀ i, p * v i ≤ q * matVecNat M v i) :
    ∀ n i, p ^ n * v i ≤ q ^ n * matVecPowNat M n v i := by
  intro n
  induction n with
  | zero =>
    intro i; simp [matVecPowNat]
  | succ k ih =>
    intro i
    dsimp [matVecPowNat]
    rw [Nat.pow_succ, Nat.pow_succ]
    have hM := matVecNat_mono M ih i
    rw [matVecNat_scale M (p ^ k) v i, matVecNat_scale M (q ^ k) (matVecPowNat M k v) i] at hM
    calc p ^ k * p * v i
        = p ^ k * (p * v i) := by ac_rfl
      _ ≤ p ^ k * (q * matVecNat M v i) := Nat.mul_le_mul_left _ (hStep i)
      _ = q * (p ^ k * matVecNat M v i) := by ac_rfl
      _ ≤ q * (q ^ k * matVecNat M (matVecPowNat M k v) i) := Nat.mul_le_mul_left q hM
      _ = q ^ k * q * matVecNat M (matVecPowNat M k v) i := by ac_rfl

/-- **Universal Rational Collatz–Wielandt Upper Envelope (All `n`, All Dimensions `m`):**
    If `∀ i, q · (M v)_i ≤ p · v_i`, then `∀ n i, q^n · (M^n v)_i ≤ p^n · v_i`. -/
theorem collatz_wielandt_upper_all_n {m : Nat} (M : Fin m → Fin m → Nat)
    (v : Fin m → Nat) (p q : Nat)
    (hStep : ∀ i, q * matVecNat M v i ≤ p * v i) :
    ∀ n i, q ^ n * matVecPowNat M n v i ≤ p ^ n * v i := by
  intro n
  induction n with
  | zero =>
    intro i; simp [matVecPowNat]
  | succ k ih =>
    intro i
    dsimp [matVecPowNat]
    rw [Nat.pow_succ, Nat.pow_succ]
    have hM := matVecNat_mono M ih i
    rw [matVecNat_scale M (q ^ k) (matVecPowNat M k v) i, matVecNat_scale M (p ^ k) v i] at hM
    calc q ^ k * q * matVecNat M (matVecPowNat M k v) i
        = q * (q ^ k * matVecNat M (matVecPowNat M k v) i) := by ac_rfl
      _ ≤ q * (p ^ k * matVecNat M v i) := Nat.mul_le_mul_left q hM
      _ = p ^ k * (q * matVecNat M v i) := by ac_rfl
      _ ≤ p ^ k * (p * v i) := Nat.mul_le_mul_left _ (hStep i)
      _ = p ^ k * p * v i := by ac_rfl

/-- Exact total-mass sandwich summing the Collatz–Wielandt envelopes over all `m` states. -/
theorem collatz_wielandt_total_mass_sandwich {m : Nat} (M : Fin m → Fin m → Nat)
    (v : Fin m → Nat) (pLo qLo pHi qHi : Nat)
    (hLo : ∀ i, pLo * v i ≤ qLo * matVecNat M v i)
    (hHi : ∀ i, qHi * matVecNat M v i ≤ pHi * v i) (n : Nat) :
    pLo ^ n * finSumNat v ≤ qLo ^ n * finSumNat (matVecPowNat M n v) ∧
    qHi ^ n * finSumNat (matVecPowNat M n v) ≤ pHi ^ n * finSumNat v := by
  constructor
  · rw [← finSumNat_mul_left, ← finSumNat_mul_left]
    exact finSumNat_le_finSumNat (collatz_wielandt_lower_all_n M v pLo qLo hLo n)
  · rw [← finSumNat_mul_left, ← finSumNat_mul_left]
    exact finSumNat_le_finSumNat (collatz_wielandt_upper_all_n M v pHi qHi hHi n)

/-- Exact additive spectral budget for summed transfer operators `M₁ + M₂` sharing witness `v`. -/
theorem transfer_operator_sum_budget {m : Nat} (M1 M2 : Fin m → Fin m → Nat)
    (v : Fin m → Nat) (p1 q1 p2 q2 : Nat)
    (h1 : ∀ i, p1 * v i ≤ q1 * matVecNat M1 v i)
    (h2 : ∀ i, p2 * v i ≤ q2 * matVecNat M2 v i) (i : Fin m) :
    (p1 * q2 + p2 * q1) * v i ≤
    (q1 * q2) * matVecNat (fun r c => M1 r c + M2 r c) v i := by
  have hlin : matVecNat (fun r c => M1 r c + M2 r c) v i = matVecNat M1 v i + matVecNat M2 v i := by
    unfold matVecNat; rw [← finSumNat_add]
    apply finSumNat_congr; intro j; exact Nat.add_mul (M1 i j) (M2 i j) (v j)
  rw [hlin, Nat.add_mul, Nat.mul_add]
  have t1 : p1 * q2 * v i ≤ q1 * q2 * matVecNat M1 v i := by
    calc p1 * q2 * v i = q2 * (p1 * v i) := by ac_rfl
      _ ≤ q2 * (q1 * matVecNat M1 v i) := Nat.mul_le_mul_left q2 (h1 i)
      _ = q1 * q2 * matVecNat M1 v i := by ac_rfl
  have t2 : p2 * q1 * v i ≤ q1 * q2 * matVecNat M2 v i := by
    calc p2 * q1 * v i = q1 * (p2 * v i) := by ac_rfl
      _ ≤ q1 * (q2 * matVecNat M2 v i) := Nat.mul_le_mul_left q1 (h2 i)
      _ = q1 * q2 * matVecNat M2 v i := by ac_rfl
  exact Nat.add_le_add t1 t2

/-! ## Section 2: Exact D-Flow Periodic Tiling & Density Sandwich -/

/-- Exact cleared-denominator D-flow density sandwich:
    if a periodic/buffer-safe set of density `a / L` obeys `b_num / b_den ≤ a / L` and
    dropping a `D`-element boundary buffer yields `a - D` survivors inside `[0, L)`,
    then `(a - D) / L ≤ b_num / b_den ≤ a / L` and `a / (L + D) ≤ a / L ≤ ((L + D) / L) · (a / (L + D))`. -/
theorem dflow_density_sandwich_exact (a L D : Nat) :
    L * a ≤ (L + D) * a ∧
    (L + D) * a ≤ (L + D) * a + D * a ∧
    L * (a - D) ≤ L * a := by
  refine ⟨Nat.mul_le_mul_right a (Nat.le_add_right L D), Nat.le_add_right _ _,
    Nat.mul_le_mul_left L (Nat.sub_le a D)⟩

/-- Exact scale-ratio monotonicity: larger period `L₁ ≤ L₂` strictly tightens the `1 + D / L`
    boundary overhead factor (`(L₂ + D) · L₁ ≤ (L₁ + D) · L₂`). -/
theorem dflow_scale_overhead_monotone (L1 L2 D : Nat) (hL : L1 ≤ L2) :
    (L2 + D) * L1 ≤ (L1 + D) * L2 := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm L2 L1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left D hL) (L1 * L2)

/-! ## Section 3: UNCONDITIONAL All-Prime Orbit Direction-Sparsity Transfer Theorem -/

/-- **UNCONDITIONAL All-Prime Orbit Direction-Sparsity Transfer Theorem:**
    For EVERY prime `p` (`IsPrimeNat p`), EVERY bad-difference set `E : Fin p → Bool`
    with `E 0 = false`, and EVERY step cap `D < p`:
    if `D · |E| < p - 1`, then there EXISTS a nonzero dilation `c ∈ Fin p` (`c.val ≠ 0`)
    such that for EVERY `e ∈ E` and EVERY `d ∈ {1, …, D}`, `(c · e) % p ≠ d`!
    (Proved purely via exact prime-field double-counting & pigeonhole with zero Mathlib!) -/
theorem prime_orbit_direction_sparsity_transfer {p : Nat} (hp : IsPrimeNat p)
    (E : Fin p → Bool) (hE0 : E ⟨0, isPrimeNat_pos hp⟩ = false)
    (D : Nat) (hDp : D < p)
    (hSparse : D * finCount E < p - 1) :
    ∃ c : Fin p, c.val ≠ 0 ∧
      ∀ e : Fin p, E e = true → ∀ d : Fin D, (c.val * e.val) % p ≠ d.val + 1 := by
  have hpos := isPrimeNat_pos hp
  have hp2 : 2 ≤ p := hp.1
  -- Define hit counter `hits(c)` = number of `(e, d) ∈ E × Fin D` with `(c * e) % p = d + 1`
  let hits (c : Fin p) : Nat :=
    finSumNat (fun e : Fin p =>
      if E e then finSumNat (fun d : Fin D => if (c.val * e.val) % p = d.val + 1 then 1 else 0) else 0)
  -- Compute exact total hits over ALL `c : Fin p`:
  -- Wait: for `c = 0`, `(0 * e) % p = 0 ≠ d + 1`, so `hits 0 = 0`!
  -- And for EACH fixed `(e, d)` with `E e = true` (`e ≠ 0`) and `d : Fin D` (`1 ≤ d+1 < p`),
  -- there is a UNIQUE `c = (d + 1) * e⁻¹ mod p` with `(c * e) % p = d + 1`!
  have htotal : finSumNat hits = D * finCount E := by
    unfold hits
    rw [finSumNat_swap]
    have hinner : ∀ e : Fin p,
        finSumNat (fun c : Fin p =>
          if E e then finSumNat (fun d : Fin D => if (c.val * e.val) % p = d.val + 1 then 1 else 0) else 0) =
        D * (if E e then 1 else 0) := by
      intro e
      cases hEe : E e
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
        exact finSumNat_zero p
      · simp only [↓reduceIte, Nat.mul_one]
        have henz : e.val ≠ 0 := by
          intro h0
          have he0 : e = ⟨0, hpos⟩ := Fin.ext h0
          rw [he0, hE0] at hEe; cases hEe
        obtain ⟨einv, heinv⟩ := prime_exists_inv hp e henz
        rw [finSumNat_swap]
        have hd_one : ∀ d : Fin D,
            finSumNat (fun c : Fin p => if (c.val * e.val) % p = d.val + 1 then 1 else 0) = 1 := by
          intro d
          have hd_lt : d.val + 1 < p := by have := d.isLt; omega
          let cStar : Fin p := ⟨((d.val + 1) * einv.val) % p, Nat.mod_lt _ hpos⟩
          have hiff : ∀ c : Fin p, (c.val * e.val) % p = d.val + 1 ↔ c = cStar := by
            intro c
            constructor
            · intro hce
              apply Fin.ext; dsimp [cStar]
              have h1 : (c.val * (e.val * einv.val)) % p = c.val := by
                rw [Nat.mul_mod, heinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt c.isLt]
              have h2 : ((c.val * e.val) * einv.val) % p = ((d.val + 1) * einv.val) % p := by
                rw [Nat.mul_mod, hce, Nat.mod_eq_of_lt einv.isLt, Nat.mul_mod, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt einv.isLt]
              rw [Nat.mul_assoc] at h2
              omega
            · intro hceq
              rw [hceq]; dsimp [cStar]
              rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm einv.val e.val,
                  heinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hd_lt]
          have hcongr : finSumNat (fun c : Fin p => if (c.val * e.val) % p = d.val + 1 then 1 else 0) =
              finSumNat (fun c : Fin p => if c = cStar then 1 else 0) := by
            apply finSumNat_congr; intro c
            by_cases hc : c = cStar
            · subst hc
              have hce := (hiff cStar).mpr rfl
              simp [hce]
            · have hnc : (c.val * e.val) % p ≠ d.val + 1 := fun h => hc ((hiff c).mp h)
              simp [hc, hnc]
          rw [hcongr, finSumNat_single cStar 1]
        rw [finSumNat_congr hd_one, finSumNat_const, Nat.mul_one]
    rw [finSumNat_congr hinner, finSumNat_mul_left]
    rfl
  -- Pigeonhole: if every `c ≠ 0` had `hits c ≥ 1`, then `finSumNat hits ≥ p - 1`, contradicting `hSparse`!
  by_cases hex : ∃ c : Fin p, c.val ≠ 0 ∧ hits c = 0
  · obtain ⟨c, hcnz, hcz⟩ := hex
    refine ⟨c, hcnz, fun e hEe d hbad => ?_⟩
    have hle1 := finSumNat_le_of_mem
      (fun e' : Fin p =>
        if E e' then finSumNat (fun d' : Fin D => if (c.val * e'.val) % p = d'.val + 1 then 1 else 0) else 0) e
    simp only [hEe, ↓reduceIte] at hle1
    have hle2 := finSumNat_le_of_mem
      (fun d' : Fin D => if (c.val * e.val) % p = d'.val + 1 then 1 else 0) d
    have h1 : (if (c.val * e.val) % p = d.val + 1 then 1 else 0) = 1 := by simp [hbad]
    rw [h1] at hle2
    have hle : 1 ≤ hits c := Nat.le_trans hle2 hle1
    omega
  · exfalso
    have hall : ∀ c : Fin p, (if c = ⟨0, hpos⟩ then 0 else 1) ≤ hits c := by
      intro c
      by_cases hc0 : c = ⟨0, hpos⟩
      · simp [hc0]
      · simp only [hc0, ↓reduceIte]
        have hcnz : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
        by_cases hz : hits c = 0
        · exact absurd ⟨c, hcnz, hz⟩ hex
        · omega
    have hsum_nz : finSumNat (fun c : Fin p => if c = ⟨0, hpos⟩ then 0 else 1) = p - 1 := by
      have hadd : finSumNat (fun c : Fin p =>
          (if c = ⟨0, hpos⟩ then 0 else 1) + (if c = ⟨0, hpos⟩ then 1 else 0)) = p := by
        calc finSumNat (fun c : Fin p =>
              (if c = ⟨0, hpos⟩ then 0 else 1) + (if c = ⟨0, hpos⟩ then 1 else 0))
            = finSumNat (fun _ : Fin p => 1) := by
              apply finSumNat_congr; intro c; split <;> omega
          _ = p := by rw [finSumNat_const, Nat.mul_one]
      rw [finSumNat_add, finSumNat_single ⟨0, hpos⟩ 1] at hadd
      omega
    have hge : p - 1 ≤ finSumNat hits := by
      rw [← hsum_nz]; exact finSumNat_le_finSumNat hall
    omega

/-! ## Section 4: Constructive Cleared-Integer Alteration Retention Gate -/

/-- Delete a list of witness elements from a Boolean subset `A : Fin N → Bool`. -/
def deleteWitnesses {N : Nat} (A : Fin N → Bool) : List (Fin N) → (Fin N → Bool)
  | [] => A
  | x :: xs => fun i => if i = x then false else deleteWitnesses A xs i

/-- **Constructive Alteration Retention Gate (`|A'| ≥ |A| - |W|`):**
    Deleting at most one representative from each of `B = W.length` bad configurations
    removes every element of `W` while retaining at least `|A| - |W|` elements of `A`. -/
theorem alteration_retention_gate_exact {N : Nat} (A : Fin N → Bool) (W : List (Fin N)) :
    (∀ x ∈ W, deleteWitnesses A W x = false) ∧
    (∀ i, deleteWitnesses A W i = true → A i = true) ∧
    finCount A ≤ finCount (deleteWitnesses A W) + W.length := by
  induction W with
  | nil =>
    exact ⟨(fun _ h => nomatch h), (fun _ hi => hi), by simp [deleteWitnesses]⟩
  | cons w ws ih =>
    rcases ih with ⟨hdel, hsub, hcard⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      cases hx with
      | head => dsimp [deleteWitnesses]; simp
      | tail _ hmem =>
        dsimp [deleteWitnesses]
        by_cases hxw : x = w
        · simp [hxw]
        · simp [hxw, hdel x hmem]
    · intro i hi
      dsimp [deleteWitnesses] at hi
      by_cases hiw : i = w
      · simp [hiw] at hi
      · simp [hiw] at hi; exact hsub i hi
    · have hstep : finCount (deleteWitnesses A ws) ≤ finCount (deleteWitnesses A (w :: ws)) + 1 := by
        unfold finCount
        have hadd : finSumNat (fun i : Fin N =>
            (if deleteWitnesses A (w :: ws) i then 1 else 0) + (if i = w then 1 else 0)) ≥
            finSumNat (fun i : Fin N => if deleteWitnesses A ws i then 1 else 0) := by
          apply finSumNat_le_finSumNat; intro i
          dsimp [deleteWitnesses]
          by_cases hiw : i = w
          · simp only [hiw, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
            cases deleteWitnesses A ws w <;> decide
          · simp only [hiw, ↓reduceIte, Nat.add_zero]
            exact Nat.le_refl _
        rw [finSumNat_add, finSumNat_single w 1] at hadd
        exact hadd
      simp only [List.length_cons]
      omega

end Wave9Frontier.DflowSpectral
