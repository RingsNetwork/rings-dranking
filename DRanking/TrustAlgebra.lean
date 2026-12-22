import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# DRanking Trust Algebra (Baseline Paper Model)

Formalizes the baseline epoch trust update from `paper/dranking.tex` (Section 4, Def. 6):
  `t_{k+1}(a) = alpha * sum_b C[b, a] * t_k(b) + (1 - alpha) * s(a)`

This module establishes:
1. `trustUpdate_mass_le_one`: Mass conservation (Invariant 1 in `dranking.tex`).
2. `trustUpdate_single_epoch_wipeout`: Single-epoch wipeout — any non-seed node
   receiving no incoming receipts in a single epoch loses 100% of its accumulated rank
   immediately, regardless of its prior trust `t(v)`.
-/

namespace DRanking

variable {V : Type*} [Fintype V]

/-- Row sub-stochasticity (Law 1: Conservation). -/
def RowSubStochastic (C : V → V → ℝ) : Prop :=
  (∀ b a, 0 ≤ C b a) ∧ (∀ b, ∑ a : V, C b a ≤ 1)

/-- Single-epoch trust update operator `t_{k+1} = alpha * C^T * t + (1 - alpha) * s`. -/
noncomputable def trustUpdate (α : ℝ) (C : V → V → ℝ) (s t : V → ℝ) (a : V) : ℝ :=
  α * (∑ b : V, C b a * t b) + (1 - α) * s a

/-- Invariant 1 (Mass): If `t` and `s` are non-negative with total mass `≤ 1` and `C` is
row sub-stochastic, then `trustUpdate` preserves total mass `≤ 1`. -/
theorem trustUpdate_mass_le_one
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ}
    (ht_nonneg : ∀ v, 0 ≤ t v)
    (ht_mass : ∑ v : V, t v ≤ 1)
    (hs_mass : ∑ v : V, s v ≤ 1) :
    ∑ a : V, trustUpdate α C s t a ≤ 1 := by
  unfold trustUpdate
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hswap :
      ∑ a : V, ∑ b : V, C b a * t b = ∑ b : V, (∑ a : V, C b a) * t b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have hle_t : ∑ b : V, (∑ a : V, C b a) * t b ≤ ∑ b : V, t b := by
    refine Finset.sum_le_sum fun b _ => ?_
    calc
      (∑ a : V, C b a) * t b ≤ 1 * t b :=
        mul_le_mul_of_nonneg_right (hC.2 b) (ht_nonneg b)
      _ = t b := one_mul _
  have hterm1 : α * ∑ b : V, (∑ a : V, C b a) * t b ≤ α := by
    calc
      α * ∑ b : V, (∑ a : V, C b a) * t b ≤ α * ∑ b : V, t b :=
        mul_le_mul_of_nonneg_left hle_t hα0
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left ht_mass hα0
      _ = α := mul_one α
  have hterm2 : (1 - α) * ∑ a : V, s a ≤ 1 - α := by
    calc
      (1 - α) * ∑ a : V, s a ≤ (1 - α) * 1 :=
        mul_le_mul_of_nonneg_left hs_mass (sub_nonneg.mpr hα1)
      _ = 1 - α := mul_one _
  linarith

/-- Memoryless Wipeout: Under the baseline `Eq. (1)`, if a non-seed node `v`
(`s v = 0`) receives no incoming receipts in epoch `k` (`∀ b, C b v = 0`), its updated trust is
identically `0`, regardless of how large its previous trust `t v` was. -/
theorem trustUpdate_single_epoch_wipeout
    {α : ℝ} {C : V → V → ℝ} {s t : V → ℝ} {v : V}
    (h_non_seed : s v = 0)
    (h_no_receipts : ∀ b : V, C b v = 0) :
    trustUpdate α C s t v = 0 := by
  unfold trustUpdate
  simp [h_non_seed, h_no_receipts]

end DRanking
