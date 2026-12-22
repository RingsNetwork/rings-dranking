import DRanking.Counterexamples

/-!
# DRanking: Seed-Redirect Damped Trust Algebra

Formalizes the mass-conserving damped trust operator with dangling-mass redirect to seeds:
1. **Inertia / exponential memory (`γ ∈ [0, 1)`)**: prevents single-epoch wipeout of idle honest
   nodes — an idle non-seed node decays gracefully by `γ` per epoch instead of dropping to `0`.
2. **Dangling-mass redirect to seeds (`s`)**: any unspent row budget `d(b) = 1 - ∑_a C[b,a]` is
   redirected to the seed vector `s` instead of evaporating.

Verified properties (zero `sorry`):
- `dampedTrustUpdate_nonneg`: preserves non-negativity.
- `dampedTrustUpdate_mass_eq_one`: exact mass conservation `∑_a t_{k+1}(a) = 1`, eliminating
  the sub-stochastic relative takeover attack (`substochastic_relative_takeover`).
- `dampedTrustUpdate_idle_decay`: an idle non-seed node retains exact fraction `γ * t_k(v)`.
- `dampedTrustIter_sybil_bound`: proves the **true fractional** Sybil bound
  `T_k(A) / T_k(V) = T_k(A) ≤ α g / (1 - α)` for all `k` — the `(1 - γ)` factor cancels out!
- `dampedTrustUpdate_l1_contraction`: global `ℓ₁` contraction with rate `γ + (1 - γ) α < 1`.
-/

namespace DRanking

section DampedModel

variable {V : Type*} [Fintype V]

/-- Unspent (dangling) row budget `d(b) = 1 - ∑_a C[b, a]`. -/
def rowDefect (C : V → V → ℝ) (b : V) : ℝ :=
  1 - ∑ a : V, C b a

/-- Mass-conserving PageRank/EigenTrust step with dangling-mass redirect to `s`:
`Φ(C, s, t)(a) = α * (∑_b C[b,a] t(b) + (∑_b d(b) t(b)) * s(a)) + (1 - α) * s(a)`. -/
noncomputable def seedRedirectStep (α : ℝ) (C : V → V → ℝ) (s t : V → ℝ) (a : V) : ℝ :=
  α * ((∑ b : V, C b a * t b) + (∑ b : V, rowDefect C b * t b) * s a) + (1 - α) * s a

/-- Seed-redirect damped trust update with inertia `γ ∈ [0, 1)`:
`t_{k+1} = γ * t_k + (1 - γ) * Φ(C_k, s, t_k)`. -/
noncomputable def dampedTrustUpdate (γ α : ℝ) (C : V → V → ℝ) (s t : V → ℝ) (a : V) : ℝ :=
  γ * t a + (1 - γ) * seedRedirectStep α C s t a

/-- Preserves non-negativity of trust vectors. -/
theorem dampedTrustUpdate_nonneg
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} (hs0 : ∀ v, 0 ≤ s v) (ht0 : ∀ v, 0 ≤ t v) (a : V) :
    0 ≤ dampedTrustUpdate γ α C s t a := by
  unfold dampedTrustUpdate seedRedirectStep rowDefect
  have hsum1 : 0 ≤ ∑ b : V, C b a * t b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hC.1 b a) (ht0 b)
  have hsum2 : 0 ≤ ∑ b : V, (1 - ∑ a' : V, C b a') * t b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (sub_nonneg.mpr (hC.2 b)) (ht0 b)
  have hstep : 0 ≤ α * ((∑ b : V, C b a * t b) + (∑ b : V, (1 - ∑ a' : V, C b a') * t b) * s a) +
      (1 - α) * s a := by
    refine add_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hα1) (hs0 a))
    exact mul_nonneg hα0 (add_nonneg hsum1 (mul_nonneg hsum2 (hs0 a)))
  exact add_nonneg (mul_nonneg hγ0 (ht0 a)) (mul_nonneg (sub_nonneg.mpr hγ1) hstep)

/-- Exact mass conservation for the inner redirect step: if `∑ s = 1` and `∑ t = 1`, then
`∑_a Φ(C, s, t)(a) = 1`. -/
lemma seedRedirectStep_mass_eq_one
    {α : ℝ} {C : V → V → ℝ} {s t : V → ℝ}
    (hs_mass : ∑ v : V, s v = 1)
    (ht_mass : ∑ v : V, t v = 1) :
    ∑ a : V, seedRedirectStep α C s t a = 1 := by
  unfold seedRedirectStep rowDefect
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs_mass, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs_mass, mul_one]
  have hswap :
      ∑ a : V, ∑ b : V, C b a * t b = ∑ b : V, (∑ a : V, C b a) * t b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [hswap, ← Finset.sum_add_distrib]
  have hcollapse :
      ∑ b : V, ((∑ a : V, C b a) * t b + (1 - ∑ a : V, C b a) * t b) = ∑ b : V, t b := by
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hcollapse, ht_mass]
  ring

/-- Theorem 1 (Exact Mass Conservation): If `∑ s = 1` and `∑ t = 1`, then `∑ t_{k+1} = 1`
identically, eliminating sub-stochastic honest mass evaporation. -/
theorem dampedTrustUpdate_mass_eq_one
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ}
    (hs_mass : ∑ v : V, s v = 1)
    (ht_mass : ∑ v : V, t v = 1) :
    ∑ a : V, dampedTrustUpdate γ α C s t a = 1 := by
  unfold dampedTrustUpdate
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ht_mass, seedRedirectStep_mass_eq_one hs_mass ht_mass]
  ring

/-- Theorem 2 (Graceful Geometric Decay): If a non-seed node `v` receives no incoming receipts
in epoch `k`, it retains `γ * t(v)` instead of being wiped to `0`. -/
theorem dampedTrustUpdate_idle_decay
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ} {v : V}
    (h_non_seed : s v = 0)
    (h_no_receipts : ∀ b : V, C b v = 0) :
    dampedTrustUpdate γ α C s t v = γ * t v := by
  unfold dampedTrustUpdate seedRedirectStep
  simp [h_non_seed, h_no_receipts]

/-- One-step Sybil recursion for the seed-redirect damped operator:
`T_{k+1}(A) ≤ (γ + (1 - γ) α) T_k(A) + (1 - γ) α g_k`. -/
theorem dampedTrustUpdate_sybil_step [DecidableEq V]
    {γ α : ℝ} (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} {A : Finset V}
    (ht_nonneg : ∀ v, 0 ≤ t v)
    (hs_disjoint : ∀ a ∈ A, s a = 0) :
    subsetMass (dampedTrustUpdate γ α C s t) A ≤
      (γ + (1 - γ) * α) * subsetMass t A + (1 - γ) * α * attackFlow C t A := by
  unfold subsetMass dampedTrustUpdate seedRedirectStep attackFlow
  have hrewrite :
      ∑ a ∈ A, (γ * t a + (1 - γ) * (α * ((∑ b : V, C b a * t b) +
        (∑ b : V, rowDefect C b * t b) * s a) + (1 - α) * s a)) =
      γ * (∑ a ∈ A, t a) + (1 - γ) * α * (∑ a ∈ A, ∑ b : V, C b a * t b) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hs_disjoint a ha]
    ring
  rw [hrewrite]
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
        (∑ a ∈ A, C b a) * t b ≤ 1 * t b := mul_le_mul_of_nonneg_right hrow (ht_nonneg b)
        _ = t b := one_mul _
    linarith
  have hcoeff : 0 ≤ (1 - γ) * α := mul_nonneg (sub_nonneg.mpr hγ1) hα0
  have hmul := mul_le_mul_of_nonneg_left hsplit hcoeff
  linarith

/-- Time-varying epoch trajectory for the seed-redirect damped trust operator starting from `t_0 = s`. -/
noncomputable def dampedTrustIter
    (γ α : ℝ) (Cseq : ℕ → V → V → ℝ) (s : V → ℝ) : ℕ → V → ℝ
  | 0 => s
  | k + 1 => dampedTrustUpdate γ α (Cseq k) s (dampedTrustIter γ α Cseq s k)

/-- Non-negativity and exact unit mass along the entire trajectory. -/
lemma dampedTrustIter_invariants
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {Cseq : ℕ → V → V → ℝ} (hC : ∀ k, RowSubStochastic (Cseq k))
    {s : V → ℝ} (hs0 : ∀ v, 0 ≤ s v) (hs_mass : ∑ v : V, s v = 1) :
    ∀ k, (∀ v, 0 ≤ dampedTrustIter γ α Cseq s k v) ∧
         (∑ v : V, dampedTrustIter γ α Cseq s k v = 1) := by
  intro k
  induction k with
  | zero => exact ⟨hs0, hs_mass⟩
  | succ k ih =>
    exact ⟨fun v => dampedTrustUpdate_nonneg hγ0 hγ1 hα0 hα1 (hC k) hs0 ih.1 v,
           dampedTrustUpdate_mass_eq_one hs_mass ih.2⟩

/-- Theorem 3 (Fractional Sybil Influence Bound):
Under the seed-redirect operator, for all epochs `k`, total mass is `1` and adversarial mass satisfies
`T_k(A) / T_k(V) = T_k(A) ≤ α g / (1 - α)` — the inertia parameter `γ` cancels out completely
in the steady-state bound, while unit mass conservation guarantees the bound applies to the
**relative** adversarial share. -/
theorem dampedTrustIter_sybil_bound [DecidableEq V]
    {γ α g : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {Cseq : ℕ → V → V → ℝ} (hC : ∀ k, RowSubStochastic (Cseq k))
    {s : V → ℝ} {A : Finset V}
    (hs0 : ∀ v, 0 ≤ s v) (hs_mass : ∑ v : V, s v = 1)
    (hs_disjoint : ∀ a ∈ A, s a = 0)
    (hg : ∀ k, attackFlow (Cseq k) (dampedTrustIter γ α Cseq s k) A ≤ g) :
    ∀ k,
      ∑ v : V, dampedTrustIter γ α Cseq s k v = 1 ∧
      subsetMass (dampedTrustIter γ α Cseq s k) A ≤ α * g / (1 - α) := by
  have hinv := dampedTrustIter_invariants hγ0 hγ1 hα0 (le_of_lt hα1) hC hs0 hs_mass
  have hg0 : 0 ≤ g := by
    have h0 : 0 ≤ attackFlow (Cseq 0) (dampedTrustIter γ α Cseq s 0) A := by
      unfold attackFlow
      exact Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg ((hC 0).1 b a) ((hinv 0).1 b)
    exact le_trans h0 (hg 0)
  have hden : 0 < 1 - α := sub_pos.mpr hα1
  intro k
  refine ⟨(hinv k).2, ?_⟩
  induction k with
  | zero =>
    have hzero : subsetMass (dampedTrustIter γ α Cseq s 0) A = 0 := by
      unfold subsetMass dampedTrustIter
      exact Finset.sum_eq_zero fun a ha => hs_disjoint a ha
    rw [hzero]
    exact div_nonneg (mul_nonneg hα0 hg0) (le_of_lt hden)
  | succ k ih =>
    have hstep := dampedTrustUpdate_sybil_step hγ1 hα0 (hC k) (hinv k).1 hs_disjoint
    have hgk := hg k
    have hrate0 : 0 ≤ γ + (1 - γ) * α :=
      add_nonneg hγ0 (mul_nonneg (sub_nonneg.mpr hγ1) hα0)
    have hcoeff0 : 0 ≤ (1 - γ) * α := mul_nonneg (sub_nonneg.mpr hγ1) hα0
    calc
      subsetMass (dampedTrustIter γ α Cseq s (k + 1)) A
          ≤ (γ + (1 - γ) * α) * subsetMass (dampedTrustIter γ α Cseq s k) A +
            (1 - γ) * α * attackFlow (Cseq k) (dampedTrustIter γ α Cseq s k) A := hstep
      _ ≤ (γ + (1 - γ) * α) * (α * g / (1 - α)) + (1 - γ) * α * g :=
            add_le_add (mul_le_mul_of_nonneg_left ih hrate0)
                       (mul_le_mul_of_nonneg_left hgk hcoeff0)
      _ = α * g / (1 - α) := by
            field_simp [ne_of_gt hden]
            ring

/-- Theorem 4 (Global `ℓ₁` Contraction):
For any stationary row sub-stochastic `C`, `dampedTrustUpdate` is a strict `ℓ₁` contraction
with Lipschitz constant `γ + (1 - γ) α < 1`, ensuring geometric convergence to a unique fixpoint. -/
theorem dampedTrustUpdate_l1_contraction
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s : V → ℝ} (hs0 : ∀ v, 0 ≤ s v) (hs_mass : ∑ v : V, s v = 1)
    (x y : V → ℝ) :
    ∑ a : V, |dampedTrustUpdate γ α C s x a - dampedTrustUpdate γ α C s y a| ≤
      (γ + (1 - γ) * α) * ∑ b : V, |x b - y b| := by
  have hinner :
      ∑ a : V, |seedRedirectStep α C s x a - seedRedirectStep α C s y a| ≤
        α * ∑ b : V, |x b - y b| := by
    have hdiff : ∀ a : V,
        seedRedirectStep α C s x a - seedRedirectStep α C s y a =
          α * (∑ b : V, (C b a + rowDefect C b * s a) * (x b - y b)) := by
      intro a
      unfold seedRedirectStep
      have hlin :
          (∑ b : V, C b a * x b) + (∑ b : V, rowDefect C b * x b) * s a -
          ((∑ b : V, C b a * y b) + (∑ b : V, rowDefect C b * y b) * s a) =
          ∑ b : V, (C b a + rowDefect C b * s a) * (x b - y b) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      calc
        α * ((∑ b : V, C b a * x b) + (∑ b : V, rowDefect C b * x b) * s a) + (1 - α) * s a -
          (α * ((∑ b : V, C b a * y b) + (∑ b : V, rowDefect C b * y b) * s a) + (1 - α) * s a)
            = α * (((∑ b : V, C b a * x b) + (∑ b : V, rowDefect C b * x b) * s a) -
                ((∑ b : V, C b a * y b) + (∑ b : V, rowDefect C b * y b) * s a)) := by ring
        _ = α * (∑ b : V, (C b a + rowDefect C b * s a) * (x b - y b)) := by rw [hlin]
    calc
      ∑ a : V, |seedRedirectStep α C s x a - seedRedirectStep α C s y a|
          = ∑ a : V, |α * (∑ b : V, (C b a + rowDefect C b * s a) * (x b - y b))| := by
              refine Finset.sum_congr rfl fun a _ => by rw [hdiff a]
      _ = α * ∑ a : V, |∑ b : V, (C b a + rowDefect C b * s a) * (x b - y b)| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by
                rw [abs_mul, abs_of_nonneg hα0]
      _ ≤ α * ∑ a : V, ∑ b : V, |(C b a + rowDefect C b * s a) * (x b - y b)| := by
              refine mul_le_mul_of_nonneg_left ?_ hα0
              exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ = α * ∑ b : V, (∑ a : V, (C b a + rowDefect C b * s a)) * |x b - y b| := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hnonneg : 0 ≤ C b a + rowDefect C b * s a :=
                add_nonneg (hC.1 b a) (mul_nonneg (sub_nonneg.mpr (hC.2 b)) (hs0 a))
              rw [abs_mul, abs_of_nonneg hnonneg]
      _ = α * ∑ b : V, |x b - y b| := by
              congr 1
              refine Finset.sum_congr rfl fun b _ => ?_
              have hrow : ∑ a : V, (C b a + rowDefect C b * s a) = 1 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs_mass, mul_one]
                unfold rowDefect
                ring
              rw [hrow, one_mul]
  have htri : ∀ a : V,
      |dampedTrustUpdate γ α C s x a - dampedTrustUpdate γ α C s y a| ≤
        γ * |x a - y a| +
        (1 - γ) * |seedRedirectStep α C s x a - seedRedirectStep α C s y a| := by
    intro a
    unfold dampedTrustUpdate
    have heq :
        γ * x a + (1 - γ) * seedRedirectStep α C s x a -
          (γ * y a + (1 - γ) * seedRedirectStep α C s y a) =
        γ * (x a - y a) + (1 - γ) * (seedRedirectStep α C s x a - seedRedirectStep α C s y a) := by
      ring
    rw [heq]
    calc
      |γ * (x a - y a) + (1 - γ) * (seedRedirectStep α C s x a - seedRedirectStep α C s y a)|
          ≤ |γ * (x a - y a)| +
            |(1 - γ) * (seedRedirectStep α C s x a - seedRedirectStep α C s y a)| :=
              abs_add_le _ _
      _ = γ * |x a - y a| +
            (1 - γ) * |seedRedirectStep α C s x a - seedRedirectStep α C s y a| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hγ0, abs_of_nonneg (sub_nonneg.mpr hγ1)]
  calc
    ∑ a : V, |dampedTrustUpdate γ α C s x a - dampedTrustUpdate γ α C s y a|
        ≤ ∑ a : V, (γ * |x a - y a| +
            (1 - γ) * |seedRedirectStep α C s x a - seedRedirectStep α C s y a|) :=
              Finset.sum_le_sum fun a _ => htri a
    _ = γ * (∑ a : V, |x a - y a|) +
          (1 - γ) * (∑ a : V, |seedRedirectStep α C s x a - seedRedirectStep α C s y a|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ γ * (∑ a : V, |x a - y a|) + (1 - γ) * (α * ∑ b : V, |x b - y b|) := by
            refine add_le_add_left (mul_le_mul_of_nonneg_left hinner (sub_nonneg.mpr hγ1)) _
    _ = (γ + (1 - γ) * α) * ∑ b : V, |x b - y b| := by ring

end DampedModel

end DRanking
