import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Fixed-Point Output Quantization: Counterexample & Relative-Share Bound

Floor quantization never overcounts absolute weight (`t_hat ≤ t · 2^φ`), yet flooring can
**inflate relative adversarial share** when honest dust loses more fractional mass than a
concentrated adversary.

This module formalizes:
1. `floor_relative_share_inflation`: explicit 5-node counterexample `(5, 2.75, 2.75, 2.75, 2.75)/16`
   where real adversarial share is `5/16 < 1/3`, yet after flooring at scale `M = 16`, the
   floored weights `(5, 2, 2, 2, 2)` give relative share `5/13 > 1/3`.
2. `floor_relative_share_bound`: exact corrected **single-step output quantization** bound —
   for any carrier of size `N = |V|` and scale `M > N` (e.g., `M = 2^φ > N`), flooring satisfies:
     `T_hat(A) / T_hat(V) ≤ T(A) / (1 - N / M)`.
   Note: this applies to final output quantization; feeding floored integers back into repeated
   iterations can collapse total mass to `0` unless an explicit denominator floor is enforced.
3. `floor_candidate_set_bound`: local candidate-set quantization bound — for any candidate
   subset `E ⊆ V` satisfying `M * T(E) > |E|` and `0 ≤ T(A ∩ E)`, flooring yields strictly
   positive candidate mass `T_hat(E) > 0` and
     `T_hat(A ∩ E) / T_hat(E) ≤ T(A ∩ E) / (T(E) - |E| / M)`.
-/

namespace DRanking

section FixedPoint

/-- Counterexample to baseline floor-quantization safety:
5 nodes with real unit-mass weights `(5/16, 11/64, 11/64, 11/64, 11/64)` and scale `M = 16`.
Real adversarial share is `5/16 < 1/3`, but after flooring `⌊M · t_v⌋`, total weight drops to
`5 + 2 + 2 + 2 + 2 = 13`, inflating relative adversarial share to `5/13 > 1/3`. -/
theorem floor_relative_share_inflation :
    let t : Fin 5 → ℝ := fun i => if i = 0 then 5 / 16 else 11 / 64
    let M : ℝ := 16
    (∑ i : Fin 5, t i = 1) ∧
    t 0 < 1 / 3 ∧
    (1 / 3 : ℝ) < ((⌊M * t 0⌋ : ℝ) / ∑ i : Fin 5, (⌊M * t i⌋ : ℝ)) := by
  dsimp only
  have h0 : (⌊(16 : ℝ) * (5 / 16)⌋ : ℤ) = 5 := by
    rw [show (16 : ℝ) * (5 / 16) = (5 : ℤ) by norm_num, Int.floor_intCast]
  have h1 : (⌊(16 : ℝ) * (11 / 64)⌋ : ℤ) = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨?_, by norm_num, ?_⟩
  · simp [Fin.sum_univ_five]
    norm_num
  · simp [Fin.sum_univ_five, h0, h1]
    norm_num

/-- Exact Fixed-Point Relative-Share Safety Bound:
For any finite node set `V` of cardinality `N = Fintype.card V`, unit-mass vector `t`
(`∑ t = 1`), and fixed-point scale `M > N` (e.g., `M = 2^φ`), floor quantization
`t_hat(v) = ⌊M · t(v)⌋` satisfies:
  1. `M - N < ∑ v, t_hat(v)` (strictly positive floored total mass), and
  2. `(∑ a ∈ A, t_hat(a)) / (∑ v, t_hat(v)) ≤ (∑ a ∈ A, t(a)) / (1 - N / M)`. -/
theorem floor_relative_share_bound
    {V : Type*} [Fintype V]
    {t : V → ℝ} {M : ℝ} (A : Finset V)
    (ht_mass : ∑ v : V, t v = 1)
    (hA_nonneg : 0 ≤ ∑ a ∈ A, t a)
    (hMN : (Fintype.card V : ℝ) < M) :
    let N : ℝ := (Fintype.card V : ℝ)
    let tHat : V → ℝ := fun v => (⌊M * t v⌋ : ℝ)
    (0 < ∑ v : V, tHat v) ∧
    (∑ a ∈ A, tHat a) / (∑ v : V, tHat v) ≤ (∑ a ∈ A, t a) / (1 - N / M) := by
  dsimp only
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg _) hMN
  have hden_pos : 0 < M - (Fintype.card V : ℝ) := sub_pos.mpr hMN
  have htot_lb : M - (Fintype.card V : ℝ) < ∑ v : V, (⌊M * t v⌋ : ℝ) := by
    have hlt : ∀ v : V, M * t v - 1 < (⌊M * t v⌋ : ℝ) := fun v => Int.sub_one_lt_floor (M * t v)
    have hcard_pos : 0 < Fintype.card V := by
      by_contra h0
      push_neg at h0
      have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp h0)
      simp [Finset.univ_eq_empty] at ht_mass
    have hne : (Finset.univ : Finset V).Nonempty := Fintype.card_pos_iff.mp hcard_pos |> fun ⟨v⟩ => ⟨v, Finset.mem_univ v⟩
    have hsum_lt : ∑ v : V, (M * t v - 1) < ∑ v : V, (⌊M * t v⌋ : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun v _ => hlt v
    have hlhs : ∑ v : V, (M * t v - 1) = M - (Fintype.card V : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht_mass, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have htot_pos : 0 < ∑ v : V, (⌊M * t v⌋ : ℝ) := lt_trans hden_pos htot_lb
  refine ⟨htot_pos, ?_⟩
  have hnum_ub : ∑ a ∈ A, (⌊M * t a⌋ : ℝ) ≤ M * ∑ a ∈ A, t a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Int.floor_le (M * t a)
  have hfrac_eq : (∑ a ∈ A, t a) / (1 - (Fintype.card V : ℝ) / M) =
      (M * ∑ a ∈ A, t a) / (M - (Fintype.card V : ℝ)) := by
    field_simp [ne_of_gt hM_pos, ne_of_gt hden_pos]
  rw [hfrac_eq]
  calc
    (∑ a ∈ A, (⌊M * t a⌋ : ℝ)) / (∑ v : V, (⌊M * t v⌋ : ℝ))
        ≤ (M * ∑ a ∈ A, t a) / (∑ v : V, (⌊M * t v⌋ : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ub (le_of_lt htot_pos)
    _ ≤ (M * ∑ a ∈ A, t a) / (M - (Fintype.card V : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hM_pos) hA_nonneg) hden_pos (le_of_lt htot_lb)

/-- Local Candidate-Set Output Quantization Bound:
For any candidate subset `E ⊆ V` with `M > 0`, `|E| < M * ∑ v ∈ E, t v`, and
`0 ≤ ∑ a ∈ A ∩ E, t a`, floor quantization `t_hat(v) = ⌊M · t(v)⌋` guarantees strictly
positive candidate mass `∑ v ∈ E, t_hat(v) > 0` and:
  `(∑ a ∈ A ∩ E, t_hat(a)) / (∑ v ∈ E, t_hat(v)) ≤ (∑ a ∈ A ∩ E, t(a)) / ((∑ v ∈ E, t(v)) - |E| / M)`. -/
theorem floor_candidate_set_bound
    {V : Type*} [DecidableEq V]
    {t : V → ℝ} {M : ℝ} (A E : Finset V)
    (hM_pos : 0 < M)
    (hAE_nonneg : 0 ≤ ∑ a ∈ A ∩ E, t a)
    (hME : (E.card : ℝ) < M * ∑ v ∈ E, t v) :
    let tHat : V → ℝ := fun v => (⌊M * t v⌋ : ℝ)
    (0 < ∑ v ∈ E, tHat v) ∧
    (∑ a ∈ A ∩ E, tHat a) / (∑ v ∈ E, tHat v) ≤
      (∑ a ∈ A ∩ E, t a) / ((∑ v ∈ E, t v) - (E.card : ℝ) / M) := by
  dsimp only
  have hden_pos : 0 < M * (∑ v ∈ E, t v) - (E.card : ℝ) := sub_pos.mpr hME
  have hne : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hME
  have htot_lb : M * (∑ v ∈ E, t v) - (E.card : ℝ) < ∑ v ∈ E, (⌊M * t v⌋ : ℝ) := by
    have hsum_lt : ∑ v ∈ E, (M * t v - 1) < ∑ v ∈ E, (⌊M * t v⌋ : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun v _ => Int.sub_one_lt_floor (M * t v)
    have hlhs : ∑ v ∈ E, (M * t v - 1) = M * (∑ v ∈ E, t v) - (E.card : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have htot_pos : 0 < ∑ v ∈ E, (⌊M * t v⌋ : ℝ) := lt_trans hden_pos htot_lb
  refine ⟨htot_pos, ?_⟩
  have hnum_ub : ∑ a ∈ A ∩ E, (⌊M * t a⌋ : ℝ) ≤ M * ∑ a ∈ A ∩ E, t a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Int.floor_le (M * t a)
  have hfrac_eq :
      (∑ a ∈ A ∩ E, t a) / ((∑ v ∈ E, t v) - (E.card : ℝ) / M) =
      (M * ∑ a ∈ A ∩ E, t a) / (M * (∑ v ∈ E, t v) - (E.card : ℝ)) := by
    field_simp [ne_of_gt hM_pos, ne_of_gt hden_pos]
  rw [hfrac_eq]
  calc
    (∑ a ∈ A ∩ E, (⌊M * t a⌋ : ℝ)) / (∑ v ∈ E, (⌊M * t v⌋ : ℝ))
        ≤ (M * ∑ a ∈ A ∩ E, t a) / (∑ v ∈ E, (⌊M * t v⌋ : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ub (le_of_lt htot_pos)
    _ ≤ (M * ∑ a ∈ A ∩ E, t a) / (M * (∑ v ∈ E, t v) - (E.card : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hM_pos) hAE_nonneg) hden_pos (le_of_lt htot_lb)

end FixedPoint

end DRanking
