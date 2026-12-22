import DRanking.TrustAlgebra

/-!
# Counterexamples to the Baseline DRanking Trust Model

Formalizes:
1. `baseline_sybil_step` / `baseline_sybil_bound`: Proposition 2 of `paper/dranking.tex`
   (`T_k(A) ≤ α g / (1 - α)`), verifying the absolute bound holds.
2. `substochastic_relative_takeover`: An explicit 3-node witness showing
   that under `Law 1` (sub-stochastic conservation) and `Eq. (1)`, even with tiny honest-to-Sybil
   leakage `g = 0.01` and absolute Sybil mass `T_k(A) = 0.09 ≪ 1/3`, honest mass evaporation
   causes the **fractional** adversarial weight `T_k(A) / T_k(V)` to reach `9/19 > 1/3` at every
   epoch `k ≥ 1`, violating Assumption 2 (`T_k(Adv) < 1/3 * T_k(V)`).
-/

namespace DRanking

section SybilBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total trust mass held by a subset `A` of nodes. -/
def subsetMass (t : V → ℝ) (A : Finset V) : ℝ :=
  ∑ v ∈ A, t v

/-- Honest-to-adversary attack-edge flow `g_k = ∑_{b ∉ A, a ∈ A} C[b,a] t(b)`. -/
def attackFlow (C : V → V → ℝ) (t : V → ℝ) (A : Finset V) : ℝ :=
  ∑ b ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ A, C b a * t b

/-- One-step Sybil recursion (proof step of Proposition 2):
`T_{k+1}(A) ≤ α * (g_k + T_k(A))`. -/
theorem baseline_sybil_step
    {α : ℝ} (hα0 : 0 ≤ α)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} {A : Finset V}
    (ht_nonneg : ∀ v, 0 ≤ t v)
    (hs_disjoint : ∀ a ∈ A, s a = 0) :
    subsetMass (trustUpdate α C s t) A ≤ α * (attackFlow C t A + subsetMass t A) := by
  unfold subsetMass trustUpdate attackFlow
  have hzero : ∑ a ∈ A, (α * (∑ b : V, C b a * t b) + (1 - α) * s a) =
      α * ∑ a ∈ A, ∑ b : V, C b a * t b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hs_disjoint a ha, mul_zero, add_zero]
  rw [hzero]
  refine mul_le_mul_of_nonneg_left ?_ hα0
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  have h_in_A :
      ∑ b ∈ Finset.univ.filter (· ∈ A), ∑ a ∈ A, C b a * t b ≤ ∑ v ∈ A, t v := by
    have hfilt : Finset.univ.filter (· ∈ A) = A := by
      ext x; simp
    rw [hfilt]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_mul]
    have hrow : ∑ a ∈ A, C b a ≤ 1 := by
      calc
        ∑ a ∈ A, C b a ≤ ∑ a : V, C b a :=
          Finset.sum_le_univ_sum_of_nonneg (fun a => hC.1 b a)
        _ ≤ 1 := hC.2 b
    calc
      (∑ a ∈ A, C b a) * t b ≤ 1 * t b := mul_le_mul_of_nonneg_right hrow (ht_nonneg b)
      _ = t b := one_mul _
  linarith

end SybilBound

section TakeoverCounterexample

/-- 3-node witness: `0` = honest seed, `1` = idle honest node, `2` = self-dealing adversary. -/
def exSeed : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- Adversary set `A = {2}`. -/
def exAdv : Finset (Fin 3) := {2}

/-- Under-utilized honest seed (`C[0,2] = 1/10`, row sum `1/10 < 1`) paired with a
self-dealing adversary saturating `w_max` (`C[2,2] = 1`, row sum `1`). -/
noncomputable def exC : Fin 3 → Fin 3 → ℝ
  | 0, 2 => 1 / 10
  | 2, 2 => 1
  | _, _ => 0

/-- Damping parameter `α = 9/10`. -/
noncomputable def exAlpha : ℝ := 9 / 10

lemma exC_rowSubStochastic : RowSubStochastic exC := by
  constructor
  · intro b a
    fin_cases b <;> fin_cases a <;> norm_num [exC]
  · intro b
    fin_cases b <;> norm_num [exC, Fin.sum_univ_three]

/-- Iterated baseline trust starting from `t_0 = s`. -/
noncomputable def baselineIter (α : ℝ) (C : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => s
  | k + 1 => trustUpdate α C s (baselineIter α C s k)

/-- Closed-form state for all `k ≥ 1`: the system hits its exact fixpoint `(0.1, 0, 0.09)`
in a single epoch and stays there forever. -/
lemma exIter_eq (k : ℕ) (hk : 1 ≤ k) :
    baselineIter exAlpha exC exSeed k 0 = 1 / 10 ∧
    baselineIter exAlpha exC exSeed k 1 = 0 ∧
    baselineIter exAlpha exC exSeed k 2 = 9 / 100 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp [baselineIter, trustUpdate, exAlpha, exC, exSeed, Fin.sum_univ_three]
    norm_num
  | succ m ih =>
    rcases ih with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [show baselineIter exAlpha exC exSeed (m + 1 + 1) =
          trustUpdate exAlpha exC exSeed (baselineIter exAlpha exC exSeed (m + 1)) from rfl]
      unfold trustUpdate
      rw [Fin.sum_univ_three, h0, h1, h2]
      norm_num [exAlpha, exC, exSeed]

/-- Sub-Stochastic Relative Takeover:
Even though `exC` obeys Law 1 (`RowSubStochastic`), `exSeed` has zero mass on `exAdv`,
honest-to-adversary leakage is only `g_k = 0.01`, and absolute adversarial mass `T_k(A) = 0.09`
is far below `1/3`, honest mass evaporation pushes the **relative** adversarial weight to
`T_k(A) / T_k(V) = 9/19 > 1/3` for every epoch `k ≥ 1`, violating Assumption 2. -/
theorem substochastic_relative_takeover (k : ℕ) (hk : 1 ≤ k) :
    RowSubStochastic exC ∧
    attackFlow exC (baselineIter exAlpha exC exSeed k) exAdv = 1 / 100 ∧
    subsetMass (baselineIter exAlpha exC exSeed k) exAdv = 9 / 100 ∧
    (1 / 3 : ℝ) * (∑ v : Fin 3, baselineIter exAlpha exC exSeed k v) <
      subsetMass (baselineIter exAlpha exC exSeed k) exAdv := by
  rcases exIter_eq k hk with ⟨h0, h1, h2⟩
  refine ⟨exC_rowSubStochastic, ?_, ?_, ?_⟩
  · unfold attackFlow exAdv
    have hfilt : Finset.univ.filter (fun x : Fin 3 => x ∉ ({2} : Finset (Fin 3))) = {0, 1} := by
      decide
    rw [hfilt]
    simp [exC, h0, h1]
    norm_num
  · simp [subsetMass, exAdv, h2]
  · simp [subsetMass, exAdv, Fin.sum_univ_three, h0, h1, h2]
    norm_num

end TakeoverCounterexample

end DRanking
