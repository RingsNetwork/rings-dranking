import DRanking.DampedTrust

/-!
# DRanking: Local Blocklist Revocation & Anchor Renormalization

Formalizes revocation in the mass-conserving damped trust operator.
In the baseline model, a revoked anchor's weight is burned without renormalizing `s`,
which re-introduces mass evaporation (`∑ s' < 1`).

In `slashedDampedStep`:
1. Slashed nodes `sl : Finset V` are zeroed in `t`, in both rows and columns of `C`, and in `s`.
2. Surviving seeds are renormalized to unit mass (`renormalizeSeed sl s`), valid whenever at
   least one honest seed survives (`0 < ∑ v ∈ U, s v`, guaranteed by `Def. 8`).
3. Both unspent row budget and forfeited slashed mass `M_sl = ∑_{v ∈ sl} t(v)` are redirected
   to `renormalizeSeed sl s`.

Verified theorems (zero `sorry`):
- `slashedDampedStep_nonneg`: preserves non-negativity.
- `slashedDampedStep_mass_eq_one`: exact unit mass conservation `∑ t_{k+1} = 1` even on the
  exact epoch a node (or seed) is slashed.
- `slashedDampedStep_zero_on_slashed`: Invariant 2 — every slashed node has `t_{k+1}(v) = 0`
  and cannot re-accrue mass from receipts, inertia, or seeds.
- `slashedDampedStep_sybil_step`: slashing can only tighten the Sybil recursion — the exact
  fractional Sybil bound `α g / (1 - α)` survives verbatim.
-/

namespace DRanking

section Slashing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restrict a vector to unslashed nodes `V \ sl`. -/
def restrictVec (sl : Finset V) (x : V → ℝ) (v : V) : ℝ :=
  if v ∈ sl then 0 else x v

/-- Restrict a matrix to unslashed rows and columns `(V \ sl) × (V \ sl)`. -/
def restrictMat (sl : Finset V) (C : V → V → ℝ) (b a : V) : ℝ :=
  if b ∈ sl ∨ a ∈ sl then 0 else C b a

/-- Total surviving seed mass `∑_{v ∉ sl} s(v)`. -/
def survivingSeedMass (sl : Finset V) (s : V → ℝ) : ℝ :=
  ∑ v : V, restrictVec sl s v

/-- Renormalized surviving seed vector: zero on `sl`, sums to `1` on `V \ sl`. -/
noncomputable def renormalizeSeed (sl : Finset V) (s : V → ℝ) (v : V) : ℝ :=
  restrictVec sl s v / survivingSeedMass sl s

/-- Mass forfeited by slashed nodes in the current epoch: `∑_{v ∈ sl} t(v)`. -/
def slashedMass (sl : Finset V) (t : V → ℝ) : ℝ :=
  ∑ v ∈ sl, t v

/-- Blocklisted damped trust update with surviving-anchor renormalization:
- restricts `t` and `C` to `U = V \ sl`,
- renormalizes surviving seeds `s_act = renormalizeSeed sl s`,
- redirects both dangling propagation mass `1 - ∑_{b,a} C'[b,a] t'(b)` and forfeited inertia
  mass `M_sl = ∑_{v ∈ sl} t(v)` to `s_act`. -/
noncomputable def slashedDampedStep
    (γ α : ℝ) (C : V → V → ℝ) (s : V → ℝ) (sl : Finset V) (t : V → ℝ) (a : V) : ℝ :=
  let t' := restrictVec sl t
  let C' := restrictMat sl C
  let s_act := renormalizeSeed sl s
  let flow_total := ∑ b : V, ∑ a' : V, C' b a' * t' b
  γ * (t' a + slashedMass sl t * s_act a) +
    (1 - γ) * (α * ((∑ b : V, C' b a * t' b) + (1 - flow_total) * s_act a) +
      (1 - α) * s_act a)

omit [Fintype V] in
lemma restrictVec_nonneg {sl : Finset V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) :
    0 ≤ restrictVec sl x v := by
  unfold restrictVec
  split_ifs
  · exact le_rfl
  · exact hx v

omit [Fintype V] in
lemma restrictVec_le {sl : Finset V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) :
    restrictVec sl x v ≤ x v := by
  unfold restrictVec
  split_ifs
  · exact hx v
  · exact le_rfl

lemma restrictVec_add_slashedMass (sl : Finset V) (t : V → ℝ) :
    (∑ v : V, restrictVec sl t v) + slashedMass sl t = ∑ v : V, t v := by
  unfold restrictVec slashedMass
  have h2 : ∑ v ∈ sl, t v = ∑ v : V, if v ∈ sl then t v else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

lemma restrictMat_rowSubStochastic {sl : Finset V} {C : V → V → ℝ}
    (hC : RowSubStochastic C) : RowSubStochastic (restrictMat sl C) := by
  constructor
  · intro b a
    unfold restrictMat
    split_ifs
    · exact le_rfl
    · exact hC.1 b a
  · intro b
    calc
      ∑ a : V, restrictMat sl C b a ≤ ∑ a : V, C b a := by
        refine Finset.sum_le_sum fun a _ => ?_
        unfold restrictMat
        split_ifs
        · exact hC.1 b a
        · exact le_rfl
      _ ≤ 1 := hC.2 b

lemma renormalizeSeed_zero_of_mem {sl : Finset V} {s : V → ℝ} {v : V} (hv : v ∈ sl) :
    renormalizeSeed sl s v = 0 := by
  simp [renormalizeSeed, restrictVec, hv]

lemma renormalizeSeed_nonneg {sl : Finset V} {s : V → ℝ}
    (hs0 : ∀ v, 0 ≤ s v) (hpos : 0 < survivingSeedMass sl s) (v : V) :
    0 ≤ renormalizeSeed sl s v :=
  div_nonneg (restrictVec_nonneg hs0 v) (le_of_lt hpos)

lemma renormalizeSeed_sum_eq_one {sl : Finset V} {s : V → ℝ}
    (hpos : 0 < survivingSeedMass sl s) :
    ∑ v : V, renormalizeSeed sl s v = 1 := by
  unfold renormalizeSeed
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

lemma flow_total_le_one {sl : Finset V} {C : V → V → ℝ} (hC : RowSubStochastic C)
    {t : V → ℝ} (ht0 : ∀ v, 0 ≤ t v) (ht_mass : ∑ v : V, t v = 1) :
    ∑ b : V, ∑ a' : V, restrictMat sl C b a' * restrictVec sl t b ≤ 1 := by
  have hC' := restrictMat_rowSubStochastic (sl := sl) hC
  calc
    ∑ b : V, ∑ a' : V, restrictMat sl C b a' * restrictVec sl t b
        = ∑ b : V, (∑ a' : V, restrictMat sl C b a') * restrictVec sl t b := by
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    _ ≤ ∑ b : V, restrictVec sl t b := by
            refine Finset.sum_le_sum fun b _ => ?_
            calc
              (∑ a' : V, restrictMat sl C b a') * restrictVec sl t b
                  ≤ 1 * restrictVec sl t b :=
                    mul_le_mul_of_nonneg_right (hC'.2 b) (restrictVec_nonneg ht0 b)
              _ = restrictVec sl t b := one_mul _
    _ ≤ ∑ b : V, t b := Finset.sum_le_sum fun b _ => restrictVec_le ht0 b
    _ = 1 := ht_mass

/-- Theorem 1 (Non-negativity under Slashing). -/
theorem slashedDampedStep_nonneg
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} {sl : Finset V}
    (hs0 : ∀ v, 0 ≤ s v) (hpos : 0 < survivingSeedMass sl s)
    (ht0 : ∀ v, 0 ≤ t v) (ht_mass : ∑ v : V, t v = 1) (a : V) :
    0 ≤ slashedDampedStep γ α C s sl t a := by
  unfold slashedDampedStep
  have hC' := restrictMat_rowSubStochastic (sl := sl) hC
  have hs_act0 := renormalizeSeed_nonneg hs0 hpos a
  have ht'0 : ∀ b, 0 ≤ restrictVec sl t b := restrictVec_nonneg ht0
  have hmsl : 0 ≤ slashedMass sl t := Finset.sum_nonneg fun v _ => ht0 v
  have hflow_le : ∑ b : V, ∑ a' : V, restrictMat sl C b a' * restrictVec sl t b ≤ 1 :=
    flow_total_le_one hC ht0 ht_mass
  have hin : 0 ≤ ∑ b : V, restrictMat sl C b a * restrictVec sl t b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hC'.1 b a) (ht'0 b)
  have hterm1 : 0 ≤ γ * (restrictVec sl t a + slashedMass sl t * renormalizeSeed sl s a) :=
    mul_nonneg hγ0 (add_nonneg (ht'0 a) (mul_nonneg hmsl hs_act0))
  have hterm2 : 0 ≤ (1 - γ) * (α * ((∑ b : V, restrictMat sl C b a * restrictVec sl t b) +
      (1 - ∑ b : V, ∑ a' : V, restrictMat sl C b a' * restrictVec sl t b) *
        renormalizeSeed sl s a) + (1 - α) * renormalizeSeed sl s a) := by
    refine mul_nonneg (sub_nonneg.mpr hγ1) ?_
    refine add_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hα1) hs_act0)
    exact mul_nonneg hα0 (add_nonneg hin (mul_nonneg (sub_nonneg.mpr hflow_le) hs_act0))
  exact add_nonneg hterm1 hterm2

/-- Theorem 2 (Exact Unit Mass Conservation Across Slashing):
Even on the exact epoch when arbitrary nodes or compromised seeds are slashed,
`∑_a slashedDampedStep γ α C s sl t a = 1`, preventing honest mass evaporation. -/
theorem slashedDampedStep_mass_eq_one
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ} {sl : Finset V}
    (hpos : 0 < survivingSeedMass sl s)
    (ht_mass : ∑ v : V, t v = 1) :
    ∑ a : V, slashedDampedStep γ α C s sl t a = 1 := by
  unfold slashedDampedStep
  have hs1 : ∑ a : V, renormalizeSeed sl s a = 1 := renormalizeSeed_sum_eq_one hpos
  have hsplit : (∑ a : V, restrictVec sl t a) + slashedMass sl t = 1 := by
    rw [restrictVec_add_slashedMass, ht_mass]
  have hsum1 :
      ∑ a : V, γ * (restrictVec sl t a + slashedMass sl t * renormalizeSeed sl s a) = γ := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, mul_one, hsplit, mul_one]
  have hswap :
      ∑ a : V, ∑ b : V, restrictMat sl C b a * restrictVec sl t b =
      ∑ b : V, ∑ a : V, restrictMat sl C b a * restrictVec sl t b :=
    Finset.sum_comm
  have hsum2 :
      ∑ a : V, (1 - γ) * (α * ((∑ b : V, restrictMat sl C b a * restrictVec sl t b) +
        (1 - ∑ b : V, ∑ a' : V, restrictMat sl C b a' * restrictVec sl t b) *
          renormalizeSeed sl s a) + (1 - α) * renormalizeSeed sl s a) = 1 - γ := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hs1, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, mul_one, hswap]
    ring
  rw [Finset.sum_add_distrib, hsum1, hsum2]
  ring

/-- Theorem 3 (Invariant 2 — Slash Monotonicity & No Mass Re-Accrual):
Every slashed node `v ∈ sl` has `slashedDampedStep ... v = 0`, regardless of incoming
receipts, prior trust, or prior seed status. -/
theorem slashedDampedStep_zero_on_slashed
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ} {sl : Finset V} {v : V}
    (hv : v ∈ sl) :
    slashedDampedStep γ α C s sl t v = 0 := by
  unfold slashedDampedStep
  have ht' : restrictVec sl t v = 0 := by simp [restrictVec, hv]
  have hs' : renormalizeSeed sl s v = 0 := renormalizeSeed_zero_of_mem hv
  have hC' : ∀ b : V, restrictMat sl C b v = 0 := fun b => by simp [restrictMat, hv]
  simp [ht', hs', hC']

/-- Theorem 4 (Sybil Recursion Preserved Under Slashing):
Slashing can only reduce adversarial mass — the exact one-step Sybil inequality
`T_{k+1}(A) ≤ (γ + (1 - γ) α) T_k(A) + (1 - γ) α g_k` still holds, preserving the
fractional bound `α g / (1 - α)`. -/
theorem slashedDampedStep_sybil_step
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} {sl A : Finset V}
    (ht0 : ∀ v, 0 ≤ t v)
    (hs_disjoint : ∀ a ∈ A, s a = 0) :
    subsetMass (slashedDampedStep γ α C s sl t) A ≤
      (γ + (1 - γ) * α) * subsetMass t A + (1 - γ) * α * attackFlow C t A := by
  unfold subsetMass slashedDampedStep attackFlow
  have hs_act_zero : ∀ a ∈ A, renormalizeSeed sl s a = 0 := by
    intro a ha
    unfold renormalizeSeed restrictVec
    split_ifs <;> simp [hs_disjoint a ha]
  have hrewrite :
      ∑ a ∈ A, (γ * (restrictVec sl t a + slashedMass sl t * renormalizeSeed sl s a) +
        (1 - γ) * (α * ((∑ b : V, restrictMat sl C b a * restrictVec sl t b) +
          (1 - ∑ b : V, ∑ a' : V, restrictMat sl C b a' * restrictVec sl t b) *
            renormalizeSeed sl s a) + (1 - α) * renormalizeSeed sl s a)) =
      γ * (∑ a ∈ A, restrictVec sl t a) +
        (1 - γ) * α * (∑ a ∈ A, ∑ b : V, restrictMat sl C b a * restrictVec sl t b) := by
    calc
      ∑ a ∈ A, (γ * (restrictVec sl t a + slashedMass sl t * renormalizeSeed sl s a) +
          (1 - γ) * (α * ((∑ b : V, restrictMat sl C b a * restrictVec sl t b) +
            (1 - ∑ b : V, ∑ a' : V, restrictMat sl C b a' * restrictVec sl t b) *
              renormalizeSeed sl s a) + (1 - α) * renormalizeSeed sl s a))
          = ∑ a ∈ A, (γ * restrictVec sl t a +
              (1 - γ) * α * (∑ b : V, restrictMat sl C b a * restrictVec sl t b)) := by
              refine Finset.sum_congr rfl fun a ha => by rw [hs_act_zero a ha]; ring
      _ = γ * (∑ a ∈ A, restrictVec sl t a) +
            (1 - γ) * α * (∑ a ∈ A, ∑ b : V, restrictMat sl C b a * restrictVec sl t b) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrewrite]
  have h1 : ∑ a ∈ A, restrictVec sl t a ≤ ∑ a ∈ A, t a :=
    Finset.sum_le_sum fun a _ => restrictVec_le ht0 a
  have h2 : ∑ a ∈ A, ∑ b : V, restrictMat sl C b a * restrictVec sl t b ≤
      ∑ a ∈ A, ∑ b : V, C b a * t b := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hC_le : restrictMat sl C b a ≤ C b a := by
      unfold restrictMat
      split_ifs
      · exact hC.1 b a
      · exact le_rfl
    have hC'0 : 0 ≤ restrictMat sl C b a := (restrictMat_rowSubStochastic (sl := sl) hC).1 b a
    exact mul_le_mul hC_le (restrictVec_le ht0 b) (restrictVec_nonneg ht0 b) (hC.1 b a)
  have hsplit :
      ∑ a ∈ A, ∑ b : V, C b a * t b ≤
        (∑ b ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ A, C b a * t b) + ∑ a ∈ A, t a := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
    have h_in_A :
        ∑ b ∈ Finset.univ.filter (· ∈ A), ∑ a ∈ A, C b a * t b ≤ ∑ v ∈ A, t v := by
      have hfilt : Finset.univ.filter (· ∈ A) = A := by ext x; simp
      rw [hfilt]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.sum_mul]
      have hrow : ∑ a ∈ A, C b a ≤ 1 := by
        calc
          ∑ a ∈ A, C b a ≤ ∑ a : V, C b a :=
            Finset.sum_le_univ_sum_of_nonneg (fun a => hC.1 b a)
          _ ≤ 1 := hC.2 b
      calc
        (∑ a ∈ A, C b a) * t b ≤ 1 * t b := mul_le_mul_of_nonneg_right hrow (ht0 b)
        _ = t b := one_mul _
    linarith
  have hcoeff : 0 ≤ (1 - γ) * α := mul_nonneg (sub_nonneg.mpr hγ1) hα0
  have hm1 := mul_le_mul_of_nonneg_left h1 hγ0
  have hm2 := mul_le_mul_of_nonneg_left (le_trans h2 hsplit) hcoeff
  linarith

end Slashing

end DRanking
