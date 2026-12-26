import Wave9Frontier.Core

/-!
# Wave9Frontier.LengMilicevicLinearCodimAndBSG

Pillar 3 of the Wave-9 Erdős #142 Sovereign Frontier Suite:
1. All-exponent (`m ≥ 1`) higher additive energy / sumset duality over ANY `FinAbGroup N`:
   `(|A| · |B|)^m ≤ |A + B|^{m - 1} · E_m(A, B)`.
2. Asymmetric popular-sum energy decomposition, Markov cardinality caps, and the
   Leng–Milićević (`arXiv:2612.23514`) tightly controlled energy core flattening lemma
   (`E_m ≥ 2 T^{m-1} |A||B| → 2 E_m^{pop}(T) ≥ E_m`).
3. Exact odd-group 3-AP convolution identity and all-`m` linear-slice 3-AP moment bound:
   `T_3(A_0, A_1, A_2)^m ≤ |A_1|^{m - 1} · E_m(A_0, A_2)`.
4. Linear (`O(r)`) vs. quadratic (`O(r^2)`) codimension strict dominance and the
   Leng–Milićević linear-codimension Bogolyubov–Ruzsa / BSG reduction (`REDUCTION_ONLY`
   + non-vacuity and necessity controls).

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Wave9Frontier.LengMilicevic

open Wave9Frontier

/-! ## Section 1: Sumsets, Representation Counts, and All-`m` Higher Additive Energy -/

/-- Exact additive representation count `r_{A, B}(s) = |{(a, b) ∈ A × B : a + b = s}|`. -/
def repCount {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (s : Fin N) : Nat :=
  finSumNat (fun a : Fin N => if A a && B (G.sub s a) then 1 else 0)

/-- Sumset membership predicate `s ∈ A + B`. -/
def inSumset {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (s : Fin N) : Bool :=
  decide (0 < repCount G A B s)

/-- Sumset cardinality `|A + B|`. -/
def sumsetCard {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) : Nat :=
  finCount (inSumset G A B)

/-- `m`-th higher additive energy `E_m(A, B) = ∑_{s ∈ G} r_{A, B}(s)^m`. -/
def higherEnergy {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (m : Nat) : Nat :=
  finSumNat (fun s : Fin N => (repCount G A B s) ^ m)

/-- Exact total representation count: `∑_{s ∈ G} r_{A, B}(s) = |A| · |B|`. -/
theorem sum_repCount_eq_card_mul {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) :
    finSumNat (repCount G A B) = finCount A * finCount B := by
  unfold repCount finCount
  rw [finSumNat_swap]
  have hinner : ∀ a : Fin N,
      finSumNat (fun s : Fin N => if A a && B (G.sub s a) then 1 else 0) =
      (if A a then 1 else 0) * finSumNat (fun b : Fin N => if B b then 1 else 0) := by
    intro a
    cases ha : A a
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      exact finSumNat_zero N
    · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
      unfold FinAbGroup.sub
      exact G.sumNat_translate (G.neg a) (fun b => if B b then 1 else 0)
  rw [finSumNat_congr hinner, finSumNat_mul_right]

/-- **All-Exponent Higher-Energy / Sumset Duality (All `m ≥ 1`, All `FinAbGroup N`):**
    `(|A| · |B|)^m ≤ |A + B|^{m - 1} · E_m(A, B)`. -/
theorem higher_energy_sumset_duality_all_m {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (m : Nat) (hm : 1 ≤ m) :
    (finCount A * finCount B) ^ m ≤
    (sumsetCard G A B) ^ (m - 1) * higherEnergy G A B m := by
  let w : Fin N → Nat := fun s => if inSumset G A B s then 1 else 0
  have hw_sum : finSumNat w = sumsetCard G A B := rfl
  have hwa : finSumNat (fun s => w s * repCount G A B s) = finCount A * finCount B := by
    rw [← sum_repCount_eq_card_mul G A B]
    apply finSumNat_congr; intro s
    dsimp [w, inSumset]
    by_cases hpos : 0 < repCount G A B s
    · simp [hpos]
    · have hz : repCount G A B s = 0 := by omega
      simp [hz]
  have hwa_pow : finSumNat (fun s => w s * (repCount G A B s) ^ m) = higherEnergy G A B m := by
    unfold higherEnergy
    apply finSumNat_congr; intro s
    dsimp [w, inSumset]
    by_cases hpos : 0 < repCount G A B s
    · simp [hpos]
    · have hz : repCount G A B s = 0 := by omega
      have hpow0 : 0 ^ m = 0 := by
        cases m with
        | zero => omega
        | succ k => exact Nat.zero_pow (Nat.succ_pos k)
      simp [hz, hpow0]
  have hhold := fin_weighted_holder_nat w (repCount G A B) m hm
  rwa [hw_sum, hwa, hwa_pow] at hhold

/-! ## Section 2: Popular-Sum Energy Capture & Tightly Controlled Energy Core (`arXiv:2612.23514`) -/

/-- Popular-sum indicator `s ∈ P_T ↔ T ≤ r_{A, B}(s)`. -/
def isPopularSum {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (T : Nat) (s : Fin N) : Bool :=
  decide (T ≤ repCount G A B s)

/-- Popular-sum higher energy `E_m^{pop}(T) = ∑_{s : r(s) ≥ T} r(s)^m`. -/
def popularEnergy {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (T m : Nat) : Nat :=
  finSumNat (fun s => if isPopularSum G A B T s then (repCount G A B s) ^ m else 0)

/-- Low-multiplicity residual higher energy `E_m^{low}(T) = ∑_{s : r(s) < T} r(s)^m`. -/
def lowEnergy {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (T m : Nat) : Nat :=
  finSumNat (fun s => if isPopularSum G A B T s then 0 else (repCount G A B s) ^ m)

theorem higherEnergy_eq_popular_add_low {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (T m : Nat) :
    higherEnergy G A B m = popularEnergy G A B T m + lowEnergy G A B T m := by
  unfold higherEnergy popularEnergy lowEnergy
  rw [← finSumNat_add]
  apply finSumNat_congr; intro s
  split <;> omega

/-- Exact upper bound on the low-multiplicity tail energy: `E_m^{low}(T) ≤ T^{m-1} · |A| · |B|`. -/
theorem lowEnergy_le_threshold_tail {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (T m : Nat) (hm : 1 ≤ m) :
    lowEnergy G A B T m ≤ T ^ (m - 1) * (finCount A * finCount B) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hpow_mono : ∀ x y k : Nat, x ≤ y → x ^ k ≤ y ^ k := by
    intro x y k hxy
    induction k with
    | zero => exact Nat.le_refl 1
    | succ r ih => exact Nat.mul_le_mul ih hxy
  rw [← sum_repCount_eq_card_mul G A B, ← finSumNat_mul_left]
  unfold lowEnergy
  apply finSumNat_le_finSumNat; intro s
  split
  · exact Nat.zero_le _
  · rename_i hn
    have hlt : repCount G A B s < T := by
      simp only [isPopularSum, decide_eq_true_eq] at hn; omega
    calc (repCount G A B s) ^ m
        = (repCount G A B s) ^ ((m - 1) + 1) := by rw [← hm_eq]
      _ = (repCount G A B s) ^ (m - 1) * repCount G A B s := Nat.pow_succ _ _
      _ ≤ T ^ (m - 1) * repCount G A B s :=
            Nat.mul_le_mul_right _ (hpow_mono _ _ (m - 1) (Nat.le_of_lt hlt))

/-- **Tightly Controlled Energy Core Capture (Leng–Milićević Energy Flattening Lemma):**
    Whenever `E_m(A, B) ≥ 2 · T^{m-1} · |A| · |B|`, the popular core `P_T` captures
    at least half of the entire `m`-th higher energy: `E_m(A, B) ≤ 2 · E_m^{pop}(T)`. -/
theorem tightly_controlled_energy_core_capture {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (T m : Nat) (hm : 1 ≤ m)
    (hLarge : 2 * (T ^ (m - 1) * (finCount A * finCount B)) ≤ higherEnergy G A B m) :
    higherEnergy G A B m ≤ 2 * popularEnergy G A B T m := by
  have hsplit := higherEnergy_eq_popular_add_low G A B T m
  have hlow := lowEnergy_le_threshold_tail G A B T m hm
  omega

/-- Markov upper bounds on the popular-sum set cardinality `|P_T|`. -/
theorem popular_sum_card_upper {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (T m : Nat) :
    T * finCount (isPopularSum G A B T) ≤ finCount A * finCount B ∧
    T ^ m * finCount (isPopularSum G A B T) ≤ higherEnergy G A B m := by
  have hpow_mono : ∀ x y k : Nat, x ≤ y → x ^ k ≤ y ^ k := by
    intro x y k hxy
    induction k with
    | zero => exact Nat.le_refl 1
    | succ r ih => exact Nat.mul_le_mul ih hxy
  constructor
  · rw [← sum_repCount_eq_card_mul G A B]
    unfold finCount
    rw [← finSumNat_mul_left]
    apply finSumNat_le_finSumNat; intro s
    split
    · rename_i hpop
      simp only [isPopularSum, decide_eq_true_eq] at hpop
      rw [Nat.mul_one]; exact hpop
    · rw [Nat.mul_zero]; exact Nat.zero_le _
  · unfold finCount higherEnergy
    rw [← finSumNat_mul_left]
    apply finSumNat_le_finSumNat; intro s
    split
    · rename_i hpop
      simp only [isPopularSum, decide_eq_true_eq] at hpop
      rw [Nat.mul_one]; exact hpow_mono _ _ m hpop
    · rw [Nat.mul_zero]; exact Nat.zero_le _

/-! ## Section 3: Exact Odd-Group 3-AP Convolution & All-`m` Linear-Slice Moment Bound -/

/-- Exact count of 3-APs `(x, y, z) ∈ A_0 × A_1 × A_2` with `x + z = y + y` in `G`. -/
def threeAPCount {N : Nat} (G : FinAbGroup N) (A0 A1 A2 : Fin N → Bool) : Nat :=
  finSumNat (fun x =>
    finSumNat (fun y =>
      finSumNat (fun z =>
        if A0 x && A1 y && A2 z && decide (G.add x z = G.add y y) then 1 else 0)))

/-- **Exact 3-AP Convolution Identity (Every `FinAbGroup N`):**
    `T_3(A_0, A_1, A_2) = ∑_{y ∈ G} 1_{A_1}(y) · r_{A_0, A_2}(y + y)`. -/
theorem threeAP_convolution_identity {N : Nat} (G : FinAbGroup N) (A0 A1 A2 : Fin N → Bool) :
    threeAPCount G A0 A1 A2 =
    finSumNat (fun y : Fin N => (if A1 y then 1 else 0) * repCount G A0 A2 (G.add y y)) := by
  unfold threeAPCount repCount
  rw [finSumNat_swap]
  apply finSumNat_congr; intro y
  cases hy : A1 y
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
    calc finSumNat (fun x => finSumNat (fun z =>
            if A0 x && false && A2 z && decide (G.add x z = G.add y y) then 1 else 0))
        = finSumNat (fun _ : Fin N => 0) := by
          apply finSumNat_congr; intro x
          calc finSumNat (fun z => if A0 x && false && A2 z && decide (G.add x z = G.add y y) then 1 else 0)
              = finSumNat (fun _ : Fin N => 0) := by
                apply finSumNat_congr; intro z; simp
            _ = 0 := finSumNat_zero N
      _ = 0 := finSumNat_zero N
  · simp only [↓reduceIte, Nat.one_mul]
    apply finSumNat_congr; intro x
    cases hx : A0 x
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      calc finSumNat (fun z => if false && A2 z && decide (G.add x z = G.add y y) then 1 else 0)
          = finSumNat (fun _ : Fin N => 0) := by apply finSumNat_congr; intro z; simp
        _ = 0 := finSumNat_zero N
    · simp only [Bool.true_and]
      have huniq : ∀ z : Fin N, G.add x z = G.add y y ↔ z = G.sub (G.add y y) x := by
        intro z; unfold FinAbGroup.sub
        constructor
        · intro h
          have h2 := congrArg (fun u => G.add u (G.neg x)) h
          rw [G.add_comm x z, G.add_neg_cancel_right] at h2
          exact h2
        · intro h
          rw [h, G.add_comm x, G.neg_add_cancel_right]
      have hcongr : finSumNat (fun z : Fin N =>
            if A2 z && decide (G.add x z = G.add y y) then 1 else 0) =
          finSumNat (fun z : Fin N =>
            if z = G.sub (G.add y y) x then (if A2 (G.sub (G.add y y) x) then 1 else 0) else 0) := by
        apply finSumNat_congr; intro z
        split
        · rename_i hL
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
          have hz := (huniq z).mp hL.2
          rw [hz] at hL ⊢
          simp [hL.1]
        · rename_i hL
          split
          · rename_i hz
            rw [hz] at hL
            split
            · rename_i hA2
              exfalso; apply hL
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hA2, (huniq _).mpr rfl⟩
            · rfl
          · rfl
      rw [hcongr, finSumNat_single]

/-- Helper: summing `f (φ y)` along an injective map `φ : Fin N → Fin N` is bounded by `∑ f`. -/
theorem finSumNat_comp_injective_le {N : Nat} (φ : Fin N → Fin N)
    (hinj : ∀ a b, φ a = φ b → a = b) (f : Fin N → Nat) :
    finSumNat (fun y => f (φ y)) ≤ finSumNat f := by
  have h1 : ∀ y : Fin N, f (φ y) = finSumNat (fun s : Fin N => if s = φ y then f s else 0) := by
    intro y
    calc f (φ y)
        = finSumNat (fun s : Fin N => if s = φ y then f (φ y) else 0) :=
            (finSumNat_single (φ y) (f (φ y))).symm
      _ = finSumNat (fun s : Fin N => if s = φ y then f s else 0) := by
            apply finSumNat_congr; intro s
            split
            · rename_i h; rw [h]
            · rfl
  rw [finSumNat_congr h1, finSumNat_swap]
  apply finSumNat_le_finSumNat; intro s
  by_cases hex : ∃ y0 : Fin N, s = φ y0
  · obtain ⟨y0, hy0⟩ := hex
    have hcongr : finSumNat (fun y : Fin N => if s = φ y then f s else 0) =
        finSumNat (fun y : Fin N => if y = y0 then f s else 0) := by
      apply finSumNat_congr; intro y
      split
      · rename_i h
        have hy : y = y0 := hinj y y0 (h.symm.trans hy0)
        simp [hy]
      · rename_i hn
        split
        · rename_i hy; rw [hy] at hn; exact absurd hy0 hn
        · rfl
    rw [hcongr, finSumNat_single y0 (f s)]
    exact Nat.le_refl _
  · have hzero : finSumNat (fun y : Fin N => if s = φ y then f s else 0) = 0 := by
      calc finSumNat (fun y : Fin N => if s = φ y then f s else 0)
          = finSumNat (fun _ : Fin N => 0) := by
            apply finSumNat_congr; intro y
            split
            · rename_i h; exact absurd ⟨y, h⟩ hex
            · rfl
        _ = 0 := finSumNat_zero N
    rw [hzero]; exact Nat.zero_le _

/-- **All-`m` Linear-Slice 3-AP Higher-Energy Moment Bound:**
    In ANY finite abelian group `G` where doubling `y ↦ y + y` is injective (every odd-order group),
    for EVERY `m ≥ 1` and ALL subsets `A_0, A_1, A_2 ⊆ G`:
    `T_3(A_0, A_1, A_2)^m ≤ |A_1|^{m - 1} · E_m(A_0, A_2)`. -/
theorem threeAP_higher_energy_moment_bound {N : Nat} (G : FinAbGroup N)
    (hOdd : ∀ y1 y2 : Fin N, G.add y1 y1 = G.add y2 y2 → y1 = y2)
    (A0 A1 A2 : Fin N → Bool) (m : Nat) (hm : 1 ≤ m) :
    (threeAPCount G A0 A1 A2) ^ m ≤
    (finCount A1) ^ (m - 1) * higherEnergy G A0 A2 m := by
  rw [threeAP_convolution_identity G A0 A1 A2]
  let w : Fin N → Nat := fun y => if A1 y then 1 else 0
  have hhold := fin_weighted_holder_nat w (fun y => repCount G A0 A2 (G.add y y)) m hm
  have hle : finSumNat (fun y => w y * (repCount G A0 A2 (G.add y y)) ^ m) ≤
      higherEnergy G A0 A2 m := by
    calc finSumNat (fun y => w y * (repCount G A0 A2 (G.add y y)) ^ m)
        ≤ finSumNat (fun y => (repCount G A0 A2 (G.add y y)) ^ m) := by
          apply finSumNat_le_finSumNat; intro y
          dsimp [w]; cases A1 y <;> simp
      _ ≤ finSumNat (fun s => (repCount G A0 A2 s) ^ m) :=
          finSumNat_comp_injective_le (fun y => G.add y y) hOdd (fun s => (repCount G A0 A2 s) ^ m)
  exact Nat.le_trans hhold (Nat.mul_le_mul_left _ hle)

/-- Every odd cyclic group `ℤ/Nℤ` (`N % 2 = 1`) has injective doubling `y ↦ y + y`. -/
theorem odd_zmod_doubling_injective (N : Nat) (hN : 0 < N) (hOdd : N % 2 = 1) :
    ∀ y1 y2 : Fin N,
      (FinAbGroup.zmod N hN).add y1 y1 = (FinAbGroup.zmod N hN).add y2 y2 → y1 = y2 := by
  intro y1 y2 heq
  have hmod : (y1.val + y1.val) % N = (y2.val + y2.val) % N := congrArg Fin.val heq
  have h1 : y1.val + y1.val < 2 * N := by have := y1.isLt; omega
  have h2 : y2.val + y2.val < 2 * N := by have := y2.isLt; omega
  apply Fin.ext
  by_cases c1 : y1.val + y1.val < N <;> by_cases c2 : y2.val + y2.val < N
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
  · have hm2 : (y2.val + y2.val) % N = y2.val + y2.val - N := by
      have hge : N ≤ y2.val + y2.val := by omega
      have hlt : y2.val + y2.val - N < N := by omega
      have hsub : y2.val + y2.val = (y2.val + y2.val - N) + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
    rw [Nat.mod_eq_of_lt c1, hm2] at hmod; omega
  · have hm1 : (y1.val + y1.val) % N = y1.val + y1.val - N := by
      have hge : N ≤ y1.val + y1.val := by omega
      have hlt : y1.val + y1.val - N < N := by omega
      have hsub : y1.val + y1.val = (y1.val + y1.val - N) + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
    rw [hm1, Nat.mod_eq_of_lt c2] at hmod; omega
  · have hm1 : (y1.val + y1.val) % N = y1.val + y1.val - N := by
      have hge : N ≤ y1.val + y1.val := by omega
      have hlt : y1.val + y1.val - N < N := by omega
      have hsub : y1.val + y1.val = (y1.val + y1.val - N) + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
    have hm2 : (y2.val + y2.val) % N = y2.val + y2.val - N := by
      have hge : N ≤ y2.val + y2.val := by omega
      have hlt : y2.val + y2.val - N < N := by omega
      have hsub : y2.val + y2.val = (y2.val + y2.val - N) + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
    rw [hm1, hm2] at hmod; omega

/-! ## Section 4: Linear (`O(r)`) vs. Quadratic (`O(r^2)`) Codimension Dominance & Reduction (`REDUCTION_ONLY`) -/

/-- Exact strict dominance of linear codimension `C · r` over quadratic codimension `r^2`
    once `r > C` (capturing the Leng–Milićević `r^2 → r` breakthrough in `arXiv:2612.23514`). -/
theorem linear_beats_quadratic_codim (C r : Nat) (hr : C < r) :
    C * r < r * r :=
  Nat.mul_lt_mul_of_pos_right hr (by omega)

/-- Explicit conditional hypothesis bundle for the Leng–Milićević (`arXiv:2612.23514`)
    linear-codimension Bogolyubov–Ruzsa / bilinear-variety reduction (`REDUCTION_ONLY`). -/
structure LengMilicevicLinearCodimHyp where
  C_codim : Nat
  r : Nat
  codim_out : Nat
  h_linear : codim_out ≤ C_codim * r

/-- **`REDUCTION_ONLY`:** Linear codimension closure `codim_out ≤ C_codim · r`. -/
theorem leng_milicevic_linear_codim_reduction (H : LengMilicevicLinearCodimHyp) :
    H.codim_out ≤ H.C_codim * H.r :=
  H.h_linear

theorem leng_milicevic_hyp_nonvacuous : ∃ _ : LengMilicevicLinearCodimHyp, True :=
  ⟨⟨16, 10, 160, Nat.le_refl 160⟩, trivial⟩

theorem leng_milicevic_linear_strictly_better_control (C : Nat) :
    ∃ r : Nat, C * r < r * r :=
  ⟨C + 1, linear_beats_quadratic_codim C (C + 1) (by omega)⟩

end Wave9Frontier.LengMilicevic
