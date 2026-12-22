import DRanking.Slashing

/-!
# DRanking: Self-Retaining Damped Trust Algebra

Core mathematical foundation for consensus-free, token-free P2P DRanking:
each node (or trust domain) `u` selects its own normalized anchor `s` (`∑ s = 1`, e.g.,
`s = e_u` for a purely subjective view, or a community seed list for a shared domain)
and evaluates the **self-retaining damped operator** over locally synced signed receipts:

  `C_eff[b, a] = C[b, a] + (1 - ∑_a' C[b, a']) · 1_{a = b}`
  `t_{k+1} = γ · t_k + (1 - γ) · [α · (C_eff^T t_k) + (1 - α) · s]`

Properties of diagonal self-retention:
- On quiet / empty epochs (`C = 0`), `C_eff = I`, slowing anchor recapture compared to
  direct seed-redirect (`26.26%` vs. `97.18%` after 10 empty epochs at `α=0.9, γ=0.7`).
- It preserves the exact worst-case fractional Sybil upper bound `T_k(A) ≤ α g / (1 - α)`
  (conditioned on `s(A) = 0` and the domain-local attack-edge flow `g`, explicitly acknowledged
  as an exogenous security assumption; note that a passive adversary also inherits
  `C_eff[a,a] = 1` without self-signing).

Verified theorems (zero `sorry`):
- `selfRetainingStep_nonneg`: preserves non-negativity.
- `selfRetainingStep_mass_eq_one`: exact unit mass conservation `∑ t_{k+1} = 1`.
- `selfRetainingStep_empty_epoch`: on an empty epoch (`C = 0`),
  `t_{k+1}(v) = (γ + (1 - γ) α) t_k(v) + (1 - γ)(1 - α) s(v)`.
- `selfRetainingStep_idle_lower`: any non-seed node `v` retains at least `γ · t_k(v)` even if
  it receives no incoming receipts (no single-epoch wipeout when `γ > 0`).
- `selfRetainingIter_sybil_bound`: exact fractional Sybil bound `T_k(A) / T_k(V) = T_k(A) ≤ α g / (1 - α)`.
- `selfRetainingStep_l1_contraction`: `ℓ₁` contraction with rate `γ + (1 - γ) α`
  (strictly `< 1` when `γ < 1, α < 1`) for fixed `C`.
- `selfRetainingIter_gossip_perturbation` & `selfRetainingIter_gossip_perturbation_min2`:
  **Conditional Input-Perturbation Stability** — two peers sharing anchor `s` whose observed
  flux differs by at most `δ` per epoch satisfy `‖t_k^(u) - t_k^(v)‖₁ ≤ min 2 ((α / (1 - α)) · δ)`.
- `blocklistedSelfRetainingStep_*`: local blocklist revocation composing `slashedDampedStep`
  with `selfRetainMat (restrictMat sl C)` (empty-list equivalence, exact unit mass, immediate
  zeroing, and Sybil recursion preservation).
-/

namespace DRanking

section SelfRetaining

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Effective row-stochastic matrix with unspent row budget retained on the signer `b` itself:
`C_eff[b, a] = C[b, a] + (1 - ∑_a' C[b, a']) · 1_{a = b}`. -/
def selfRetainMat (C : V → V → ℝ) (b a : V) : ℝ :=
  C b a + if a = b then (1 - ∑ a' : V, C b a') else 0

lemma selfRetainMat_nonneg {C : V → V → ℝ} (hC : RowSubStochastic C) (b a : V) :
    0 ≤ selfRetainMat C b a := by
  unfold selfRetainMat
  split_ifs
  · exact add_nonneg (hC.1 b a) (sub_nonneg.mpr (hC.2 b))
  · rw [add_zero]; exact hC.1 b a

lemma selfRetainMat_row_sum_eq_one (C : V → V → ℝ) (b : V) :
    ∑ a : V, selfRetainMat C b a = 1 := by
  unfold selfRetainMat
  rw [Finset.sum_add_distrib]
  simp

/-- Self-retaining damped trust update:
`t_{k+1}(a) = γ t_k(a) + (1 - γ) [α (C_eff^T t_k)(a) + (1 - α) s(a)]`. -/
noncomputable def selfRetainingStep
    (γ α : ℝ) (C : V → V → ℝ) (s t : V → ℝ) (a : V) : ℝ :=
  γ * t a + (1 - γ) * (α * (∑ b : V, selfRetainMat C b a * t b) + (1 - α) * s a)

/-- Theorem 1 (Non-negativity). -/
theorem selfRetainingStep_nonneg
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} (hs0 : ∀ v, 0 ≤ s v) (ht0 : ∀ v, 0 ≤ t v) (a : V) :
    0 ≤ selfRetainingStep γ α C s t a := by
  unfold selfRetainingStep
  have hsum : 0 ≤ ∑ b : V, selfRetainMat C b a * t b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (selfRetainMat_nonneg hC b a) (ht0 b)
  exact add_nonneg (mul_nonneg hγ0 (ht0 a))
    (mul_nonneg (sub_nonneg.mpr hγ1)
      (add_nonneg (mul_nonneg hα0 hsum) (mul_nonneg (sub_nonneg.mpr hα1) (hs0 a))))

/-- Theorem 2 (Exact Unit Mass Conservation):
If `∑ s = 1` and `∑ t = 1`, then `∑ t_{k+1} = 1` identically. -/
theorem selfRetainingStep_mass_eq_one
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ}
    (hs_mass : ∑ v : V, s v = 1) (ht_mass : ∑ v : V, t v = 1) :
    ∑ a : V, selfRetainingStep γ α C s t a = 1 := by
  unfold selfRetainingStep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ht_mass]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs_mass, mul_one]
  have hswap :
      ∑ a : V, ∑ b : V, selfRetainMat C b a * t b = ∑ b : V, t b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, selfRetainMat_row_sum_eq_one, one_mul]
  rw [hswap, ht_mass]
  ring

/-- Theorem 3 (Empty Epoch Retention):
On an empty epoch (`C = 0`), `C_eff = I`, so trust moves only `(1 - γ)(1 - α)` toward `s`
instead of `(1 - γ)` under seed-redirect. -/
theorem selfRetainingStep_empty_epoch
    {γ α : ℝ} {s t : V → ℝ} (v : V) :
    selfRetainingStep γ α (fun _ _ => 0) s t v =
      (γ + (1 - γ) * α) * t v + (1 - γ) * (1 - α) * s v := by
  unfold selfRetainingStep selfRetainMat
  have hsum : ∑ b : V, (0 + if v = b then (1 - ∑ _a' : V, (0 : ℝ)) else 0) * t b = t v := by
    simp
  rw [hsum]
  ring

/-- Theorem 4 (No Single-Epoch Wipeout):
Even if node `v` receives zero incoming receipts, `t_{k+1}(v) ≥ γ · t_k(v)`. -/
theorem selfRetainingStep_idle_lower
    {γ α : ℝ} (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} (hs0 : ∀ w, 0 ≤ s w) (ht0 : ∀ w, 0 ≤ t w) (v : V) :
    γ * t v ≤ selfRetainingStep γ α C s t v := by
  unfold selfRetainingStep
  have hsum : 0 ≤ ∑ b : V, selfRetainMat C b v * t b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (selfRetainMat_nonneg hC b v) (ht0 b)
  have hnonneg : 0 ≤ (1 - γ) * (α * (∑ b : V, selfRetainMat C b v * t b) + (1 - α) * s v) :=
    mul_nonneg (sub_nonneg.mpr hγ1)
      (add_nonneg (mul_nonneg hα0 hsum) (mul_nonneg (sub_nonneg.mpr hα1) (hs0 v)))
  linarith

/-- One-step Sybil recursion: self-retention preserves the worst-case Sybil upper bound over `C`. -/
theorem selfRetainingStep_sybil_step
    {γ α : ℝ} (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} {A : Finset V}
    (ht0 : ∀ v, 0 ≤ t v)
    (hs_disjoint : ∀ a ∈ A, s a = 0) :
    subsetMass (selfRetainingStep γ α C s t) A ≤
      (γ + (1 - γ) * α) * subsetMass t A + (1 - γ) * α * attackFlow C t A := by
  unfold subsetMass selfRetainingStep attackFlow
  have hrewrite :
      ∑ a ∈ A, (γ * t a + (1 - γ) * (α * (∑ b : V, selfRetainMat C b a * t b) + (1 - α) * s a)) =
      γ * (∑ a ∈ A, t a) + (1 - γ) * α * (∑ a ∈ A, ∑ b : V, selfRetainMat C b a * t b) := by
    calc
      ∑ a ∈ A, (γ * t a + (1 - γ) * (α * (∑ b : V, selfRetainMat C b a * t b) + (1 - α) * s a))
          = ∑ a ∈ A, (γ * t a + (1 - γ) * α * (∑ b : V, selfRetainMat C b a * t b)) := by
              refine Finset.sum_congr rfl fun a ha => by rw [hs_disjoint a ha]; ring
      _ = γ * (∑ a ∈ A, t a) +
            (1 - γ) * α * (∑ a ∈ A, ∑ b : V, selfRetainMat C b a * t b) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrewrite]
  have hsplit :
      ∑ a ∈ A, ∑ b : V, selfRetainMat C b a * t b ≤
        (∑ b ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ A, C b a * t b) + ∑ a ∈ A, t a := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
    have h_in_A :
        ∑ b ∈ Finset.univ.filter (· ∈ A), ∑ a ∈ A, selfRetainMat C b a * t b ≤ ∑ v ∈ A, t v := by
      have hfilt : Finset.univ.filter (· ∈ A) = A := by ext x; simp
      rw [hfilt]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.sum_mul]
      have hrow : ∑ a ∈ A, selfRetainMat C b a ≤ 1 := by
        calc
          ∑ a ∈ A, selfRetainMat C b a ≤ ∑ a : V, selfRetainMat C b a :=
            Finset.sum_le_univ_sum_of_nonneg (fun a => selfRetainMat_nonneg hC b a)
          _ = 1 := selfRetainMat_row_sum_eq_one C b
      calc
        (∑ a ∈ A, selfRetainMat C b a) * t b ≤ 1 * t b :=
          mul_le_mul_of_nonneg_right hrow (ht0 b)
        _ = t b := one_mul _
    have h_out_A :
        ∑ b ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ A, selfRetainMat C b a * t b =
        ∑ b ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ A, C b a * t b := by
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ b := by
        intro heq
        exact (Finset.mem_filter.mp hb).2 (heq ▸ ha)
      simp [selfRetainMat, hne]
    rw [h_out_A]
    linarith
  have hcoeff : 0 ≤ (1 - γ) * α := mul_nonneg (sub_nonneg.mpr hγ1) hα0
  have hmul := mul_le_mul_of_nonneg_left hsplit hcoeff
  linarith

/-- Time-varying trajectory of the self-retaining operator from `t_0 = s`. -/
noncomputable def selfRetainingIter
    (γ α : ℝ) (Cseq : ℕ → V → V → ℝ) (s : V → ℝ) : ℕ → V → ℝ
  | 0 => s
  | k + 1 => selfRetainingStep γ α (Cseq k) s (selfRetainingIter γ α Cseq s k)

lemma selfRetainingIter_invariants
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {Cseq : ℕ → V → V → ℝ} (hC : ∀ k, RowSubStochastic (Cseq k))
    {s : V → ℝ} (hs0 : ∀ v, 0 ≤ s v) (hs_mass : ∑ v : V, s v = 1) :
    ∀ k, (∀ v, 0 ≤ selfRetainingIter γ α Cseq s k v) ∧
         (∑ v : V, selfRetainingIter γ α Cseq s k v = 1) := by
  intro k
  induction k with
  | zero => exact ⟨hs0, hs_mass⟩
  | succ k ih =>
    exact ⟨fun v => selfRetainingStep_nonneg hγ0 hγ1 hα0 hα1 (hC k) hs0 ih.1 v,
           selfRetainingStep_mass_eq_one hs_mass ih.2⟩

/-- Theorem 5 (Conditional Fractional Sybil Bound under Self-Retention):
Given exogenous domain-local attack-edge bound `attackFlow (Cseq k) t_k A ≤ g` and
anchor disjoint from `A`, `∑ t_k = 1` and `T_k(A) ≤ α g / (1 - α)` for all `k`. -/
theorem selfRetainingIter_sybil_bound
    {γ α g : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {Cseq : ℕ → V → V → ℝ} (hC : ∀ k, RowSubStochastic (Cseq k))
    {s : V → ℝ} {A : Finset V}
    (hs0 : ∀ v, 0 ≤ s v) (hs_mass : ∑ v : V, s v = 1)
    (hs_disjoint : ∀ a ∈ A, s a = 0)
    (hg : ∀ k, attackFlow (Cseq k) (selfRetainingIter γ α Cseq s k) A ≤ g) :
    ∀ k,
      ∑ v : V, selfRetainingIter γ α Cseq s k v = 1 ∧
      subsetMass (selfRetainingIter γ α Cseq s k) A ≤ α * g / (1 - α) := by
  have hinv := selfRetainingIter_invariants hγ0 hγ1 hα0 (le_of_lt hα1) hC hs0 hs_mass
  have hg0 : 0 ≤ g := by
    have h0 : 0 ≤ attackFlow (Cseq 0) (selfRetainingIter γ α Cseq s 0) A := by
      unfold attackFlow
      exact Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg ((hC 0).1 b a) ((hinv 0).1 b)
    exact le_trans h0 (hg 0)
  have hden : 0 < 1 - α := sub_pos.mpr hα1
  intro k
  refine ⟨(hinv k).2, ?_⟩
  induction k with
  | zero =>
    have hzero : subsetMass (selfRetainingIter γ α Cseq s 0) A = 0 := by
      unfold subsetMass selfRetainingIter
      exact Finset.sum_eq_zero fun a ha => hs_disjoint a ha
    rw [hzero]
    exact div_nonneg (mul_nonneg hα0 hg0) (le_of_lt hden)
  | succ k ih =>
    have hstep := selfRetainingStep_sybil_step hγ1 hα0 (hC k) (hinv k).1 hs_disjoint
    have hrate0 : 0 ≤ γ + (1 - γ) * α :=
      add_nonneg hγ0 (mul_nonneg (sub_nonneg.mpr hγ1) hα0)
    have hcoeff0 : 0 ≤ (1 - γ) * α := mul_nonneg (sub_nonneg.mpr hγ1) hα0
    calc
      subsetMass (selfRetainingIter γ α Cseq s (k + 1)) A
          ≤ (γ + (1 - γ) * α) * subsetMass (selfRetainingIter γ α Cseq s k) A +
            (1 - γ) * α * attackFlow (Cseq k) (selfRetainingIter γ α Cseq s k) A := hstep
      _ ≤ (γ + (1 - γ) * α) * (α * g / (1 - α)) + (1 - γ) * α * g :=
            add_le_add (mul_le_mul_of_nonneg_left ih hrate0)
                       (mul_le_mul_of_nonneg_left (hg k) hcoeff0)
      _ = α * g / (1 - α) := by
            field_simp [ne_of_gt hden]
            ring

/-- Theorem 6 (`ℓ₁` Contraction for Fixed `C`):
For any fixed row sub-stochastic `C`, `selfRetainingStep` is an `ℓ₁` contraction with
rate `γ + (1 - γ) α` (strictly `< 1` whenever `γ < 1` and `α < 1`). -/
theorem selfRetainingStep_l1_contraction
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    (s x y : V → ℝ) :
    ∑ a : V, |selfRetainingStep γ α C s x a - selfRetainingStep γ α C s y a| ≤
      (γ + (1 - γ) * α) * ∑ b : V, |x b - y b| := by
  have hinner :
      ∑ a : V, |(∑ b : V, selfRetainMat C b a * x b) - (∑ b : V, selfRetainMat C b a * y b)| ≤
        ∑ b : V, |x b - y b| := by
    calc
      ∑ a : V, |(∑ b : V, selfRetainMat C b a * x b) - (∑ b : V, selfRetainMat C b a * y b)|
          = ∑ a : V, |∑ b : V, selfRetainMat C b a * (x b - y b)| := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ a : V, ∑ b : V, |selfRetainMat C b a * (x b - y b)| :=
              Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : V, (∑ a : V, selfRetainMat C b a) * |x b - y b| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [abs_mul, abs_of_nonneg (selfRetainMat_nonneg hC b a)]
      _ = ∑ b : V, |x b - y b| := by
              refine Finset.sum_congr rfl fun b _ => by
                rw [selfRetainMat_row_sum_eq_one, one_mul]
  have htri : ∀ a : V,
      |selfRetainingStep γ α C s x a - selfRetainingStep γ α C s y a| ≤
        γ * |x a - y a| +
        (1 - γ) * α * |(∑ b : V, selfRetainMat C b a * x b) -
                        (∑ b : V, selfRetainMat C b a * y b)| := by
    intro a
    unfold selfRetainingStep
    have heq :
        γ * x a + (1 - γ) * (α * (∑ b : V, selfRetainMat C b a * x b) + (1 - α) * s a) -
          (γ * y a + (1 - γ) * (α * (∑ b : V, selfRetainMat C b a * y b) + (1 - α) * s a)) =
        γ * (x a - y a) +
          (1 - γ) * α * ((∑ b : V, selfRetainMat C b a * x b) -
                          (∑ b : V, selfRetainMat C b a * y b)) := by
      ring
    rw [heq]
    calc
      |γ * (x a - y a) +
        (1 - γ) * α * ((∑ b : V, selfRetainMat C b a * x b) -
                        (∑ b : V, selfRetainMat C b a * y b))|
          ≤ |γ * (x a - y a)| +
            |(1 - γ) * α * ((∑ b : V, selfRetainMat C b a * x b) -
                             (∑ b : V, selfRetainMat C b a * y b))| :=
              abs_add_le _ _
      _ = γ * |x a - y a| +
            (1 - γ) * α * |(∑ b : V, selfRetainMat C b a * x b) -
                            (∑ b : V, selfRetainMat C b a * y b)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hγ0,
                  abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) hα0)]
  calc
    ∑ a : V, |selfRetainingStep γ α C s x a - selfRetainingStep γ α C s y a|
        ≤ ∑ a : V, (γ * |x a - y a| +
            (1 - γ) * α * |(∑ b : V, selfRetainMat C b a * x b) -
                            (∑ b : V, selfRetainMat C b a * y b)|) :=
              Finset.sum_le_sum fun a _ => htri a
    _ = γ * (∑ a : V, |x a - y a|) +
          (1 - γ) * α * (∑ a : V, |(∑ b : V, selfRetainMat C b a * x b) -
                                    (∑ b : V, selfRetainMat C b a * y b)|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ γ * (∑ a : V, |x a - y a|) + (1 - γ) * α * (∑ b : V, |x b - y b|) :=
            add_le_add_left (mul_le_mul_of_nonneg_left hinner
              (mul_nonneg (sub_nonneg.mpr hγ1) hα0)) _
    _ = (γ + (1 - γ) * α) * ∑ b : V, |x b - y b| := by ring

/-- Theorem 7 (Consensus-Free Gossip Perturbation Stability):
Two honest peers `u, v` sharing anchor `s` that observe slightly different gossiped receipt
matrices `C₁, C₂` with per-epoch flux discrepancy `≤ δ` maintain bounded `ℓ₁` ranking
divergence `‖t_k^(1) - t_k^(2)‖₁ ≤ (α / (1 - α)) · δ` for all `k` — without BFT consensus. -/
theorem selfRetainingIter_gossip_perturbation
    {γ α δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ)
    {C₁ C₂ : ℕ → V → V → ℝ}
    (hC₂ : ∀ k, RowSubStochastic (C₂ k))
    (s : V → ℝ)
    (hdisc : ∀ k,
      ∑ a : V, |(∑ b : V, selfRetainMat (C₁ k) b a * selfRetainingIter γ α C₁ s k b) -
                (∑ b : V, selfRetainMat (C₂ k) b a * selfRetainingIter γ α C₁ s k b)| ≤ δ) :
    ∀ k,
      ∑ a : V, |selfRetainingIter γ α C₁ s k a - selfRetainingIter γ α C₂ s k a| ≤
        α * δ / (1 - α) := by
  have hden : 0 < 1 - α := sub_pos.mpr hα1
  intro k
  induction k with
  | zero =>
    simp only [selfRetainingIter, sub_self, abs_zero, Finset.sum_const_zero]
    exact div_nonneg (mul_nonneg hα0 hδ0) (le_of_lt hden)
  | succ k ih =>
    let t₁ := selfRetainingIter γ α C₁ s k
    let t₂ := selfRetainingIter γ α C₂ s k
    have hsplit : ∀ a : V,
        |selfRetainingStep γ α (C₁ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₂ a| ≤
        |selfRetainingStep γ α (C₁ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₁ a| +
        |selfRetainingStep γ α (C₂ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₂ a| := by
      intro a
      simpa using abs_sub_le
        (selfRetainingStep γ α (C₁ k) s t₁ a)
        (selfRetainingStep γ α (C₂ k) s t₁ a)
        (selfRetainingStep γ α (C₂ k) s t₂ a)
    have hpart1 :
        ∑ a : V, |selfRetainingStep γ α (C₁ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₁ a| ≤
          (1 - γ) * α * δ := by
      have hcoeff : 0 ≤ (1 - γ) * α := mul_nonneg (sub_nonneg.mpr hγ1) hα0
      calc
        ∑ a : V, |selfRetainingStep γ α (C₁ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₁ a|
            = ∑ a : V, (1 - γ) * α *
                |(∑ b : V, selfRetainMat (C₁ k) b a * t₁ b) -
                 (∑ b : V, selfRetainMat (C₂ k) b a * t₁ b)| := by
                refine Finset.sum_congr rfl fun a _ => ?_
                unfold selfRetainingStep
                have heq :
                    γ * t₁ a + (1 - γ) * (α * (∑ b : V, selfRetainMat (C₁ k) b a * t₁ b) +
                      (1 - α) * s a) -
                    (γ * t₁ a + (1 - γ) * (α * (∑ b : V, selfRetainMat (C₂ k) b a * t₁ b) +
                      (1 - α) * s a)) =
                    (1 - γ) * α * ((∑ b : V, selfRetainMat (C₁ k) b a * t₁ b) -
                                   (∑ b : V, selfRetainMat (C₂ k) b a * t₁ b)) := by ring
                rw [heq, abs_mul, abs_of_nonneg hcoeff]
        _ = (1 - γ) * α * ∑ a : V,
                |(∑ b : V, selfRetainMat (C₁ k) b a * t₁ b) -
                 (∑ b : V, selfRetainMat (C₂ k) b a * t₁ b)| := by rw [← Finset.mul_sum]
        _ ≤ (1 - γ) * α * δ := mul_le_mul_of_nonneg_left (hdisc k) hcoeff
    have hpart2 :
        ∑ a : V, |selfRetainingStep γ α (C₂ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₂ a| ≤
          (γ + (1 - γ) * α) * (α * δ / (1 - α)) := by
      have hrate0 : 0 ≤ γ + (1 - γ) * α :=
        add_nonneg hγ0 (mul_nonneg (sub_nonneg.mpr hγ1) hα0)
      exact le_trans (selfRetainingStep_l1_contraction hγ0 hγ1 hα0 (hC₂ k) s t₁ t₂)
        (mul_le_mul_of_nonneg_left ih hrate0)
    calc
      ∑ a : V, |selfRetainingIter γ α C₁ s (k + 1) a - selfRetainingIter γ α C₂ s (k + 1) a|
          ≤ ∑ a : V, (|selfRetainingStep γ α (C₁ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₁ a| +
                      |selfRetainingStep γ α (C₂ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₂ a|) :=
            Finset.sum_le_sum fun a _ => hsplit a
      _ = (∑ a : V, |selfRetainingStep γ α (C₁ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₁ a|) +
          (∑ a : V, |selfRetainingStep γ α (C₂ k) s t₁ a - selfRetainingStep γ α (C₂ k) s t₂ a|) :=
            Finset.sum_add_distrib
      _ ≤ (1 - γ) * α * δ + (γ + (1 - γ) * α) * (α * δ / (1 - α)) :=
            add_le_add hpart1 hpart2
      _ = α * δ / (1 - α) := by
            field_simp [ne_of_gt hden]
            ring

/-- Corollary (Simplex-Capped Conditional Input-Perturbation Stability):
When both `C₁` and `C₂` are row sub-stochastic and `s` is a probability distribution
(`s ≥ 0`, `∑ s = 1`), the `ℓ₁` divergence between `t_k^(1)` and `t_k^(2)` is bounded by
`min 2 (α * δ / (1 - α))` for all `k`. -/
theorem selfRetainingIter_gossip_perturbation_min2
    {γ α δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ)
    {C₁ C₂ : ℕ → V → V → ℝ}
    (hC₁ : ∀ k, RowSubStochastic (C₁ k))
    (hC₂ : ∀ k, RowSubStochastic (C₂ k))
    {s : V → ℝ} (hs0 : ∀ v, 0 ≤ s v) (hs_mass : ∑ v : V, s v = 1)
    (hdisc : ∀ k,
      ∑ a : V, |(∑ b : V, selfRetainMat (C₁ k) b a * selfRetainingIter γ α C₁ s k b) -
                (∑ b : V, selfRetainMat (C₂ k) b a * selfRetainingIter γ α C₁ s k b)| ≤ δ) :
    ∀ k,
      ∑ a : V, |selfRetainingIter γ α C₁ s k a - selfRetainingIter γ α C₂ s k a| ≤
        min 2 (α * δ / (1 - α)) := by
  have hinv₁ := selfRetainingIter_invariants hγ0 hγ1 hα0 (le_of_lt hα1) hC₁ hs0 hs_mass
  have hinv₂ := selfRetainingIter_invariants hγ0 hγ1 hα0 (le_of_lt hα1) hC₂ hs0 hs_mass
  have hpert := selfRetainingIter_gossip_perturbation hγ0 hγ1 hα0 hα1 hδ0 hC₂ s hdisc
  intro k
  refine le_min ?_ (hpert k)
  calc
    ∑ a : V, |selfRetainingIter γ α C₁ s k a - selfRetainingIter γ α C₂ s k a|
        ≤ ∑ a : V, (|selfRetainingIter γ α C₁ s k a| + |selfRetainingIter γ α C₂ s k a|) :=
          Finset.sum_le_sum fun a _ => abs_sub _ _
    _ = (∑ a : V, selfRetainingIter γ α C₁ s k a) +
        (∑ a : V, selfRetainingIter γ α C₂ s k a) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => abs_of_nonneg ((hinv₁ k).1 a)
          · refine Finset.sum_congr rfl fun a _ => abs_of_nonneg ((hinv₂ k).1 a)
    _ = 2 := by rw [(hinv₁ k).2, (hinv₂ k).2]; norm_num

end SelfRetaining

section LocalBlocklist

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local blocklist revocation: applies `slashedDampedStep` to the self-retaining matrix
built over the restricted receipt graph `restrictMat sl C`.
When `sl = ∅` and `∑ t = 1`, this coincides identically with `selfRetainingStep`. -/
noncomputable def blocklistedSelfRetainingStep
    (γ α : ℝ) (C : V → V → ℝ) (s : V → ℝ) (sl : Finset V) (t : V → ℝ) (a : V) : ℝ :=
  slashedDampedStep γ α (selfRetainMat (restrictMat sl C)) s sl t a

lemma selfRetainMat_rowSubStochastic {C : V → V → ℝ} (hC : RowSubStochastic C) :
    RowSubStochastic (selfRetainMat C) :=
  ⟨selfRetainMat_nonneg hC, fun b => le_of_eq (selfRetainMat_row_sum_eq_one C b)⟩

/-- Empty-blocklist equivalence: when `sl = ∅`, `∑ s = 1`, and `∑ t = 1`,
`blocklistedSelfRetainingStep` reduces identically to `selfRetainingStep`. -/
theorem blocklistedSelfRetainingStep_empty
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ}
    (hs_mass : ∑ v : V, s v = 1) (ht_mass : ∑ v : V, t v = 1) (a : V) :
    blocklistedSelfRetainingStep γ α C s ∅ t a = selfRetainingStep γ α C s t a := by
  unfold blocklistedSelfRetainingStep slashedDampedStep selfRetainingStep
  have hrestrictVec : ∀ x : V → ℝ, restrictVec (∅ : Finset V) x = x := by
    intro x; funext v; simp [restrictVec]
  have hrestrictMat : ∀ M : V → V → ℝ, restrictMat (∅ : Finset V) M = M := by
    intro M; funext b a'; simp [restrictMat]
  have hsurv : survivingSeedMass (∅ : Finset V) s = 1 := by
    unfold survivingSeedMass; rw [hrestrictVec]; exact hs_mass
  have hrenorm : renormalizeSeed (∅ : Finset V) s = s := by
    funext v; unfold renormalizeSeed; rw [hrestrictVec, hsurv, div_one]
  have hsl : slashedMass (∅ : Finset V) t = 0 := by simp [slashedMass]
  have hflow : ∑ b : V, ∑ a' : V, selfRetainMat C b a' * t b = 1 := by
    calc
      ∑ b : V, ∑ a' : V, selfRetainMat C b a' * t b
          = ∑ b : V, (∑ a' : V, selfRetainMat C b a') * t b := by
              refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      _ = ∑ b : V, t b := by
              refine Finset.sum_congr rfl fun b _ => by rw [selfRetainMat_row_sum_eq_one, one_mul]
      _ = 1 := ht_mass
  rw [hrestrictVec, hrestrictMat, hrestrictMat, hrenorm, hsl]
  dsimp only
  rw [hflow]
  ring

/-- Non-negativity under local blocklist revocation. -/
theorem blocklistedSelfRetainingStep_nonneg
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} {sl : Finset V}
    (hs0 : ∀ v, 0 ≤ s v) (hpos : 0 < survivingSeedMass sl s)
    (ht0 : ∀ v, 0 ≤ t v) (ht_mass : ∑ v : V, t v = 1) (a : V) :
    0 ≤ blocklistedSelfRetainingStep γ α C s sl t a :=
  slashedDampedStep_nonneg hγ0 hγ1 hα0 hα1
    (selfRetainMat_rowSubStochastic (restrictMat_rowSubStochastic hC))
    hs0 hpos ht0 ht_mass a

/-- Exact unit mass conservation under local blocklist revocation. -/
theorem blocklistedSelfRetainingStep_mass_eq_one
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ} {sl : Finset V}
    (hpos : 0 < survivingSeedMass sl s) (ht_mass : ∑ v : V, t v = 1) :
    ∑ a : V, blocklistedSelfRetainingStep γ α C s sl t a = 1 :=
  slashedDampedStep_mass_eq_one hpos ht_mass

/-- Immediate zeroing of every blocklisted peer `v ∈ sl`. -/
theorem blocklistedSelfRetainingStep_zero_on_slashed
    {γ α : ℝ} {C : V → V → ℝ} {s t : V → ℝ} {sl : Finset V} {v : V} (hv : v ∈ sl) :
    blocklistedSelfRetainingStep γ α C s sl t v = 0 :=
  slashedDampedStep_zero_on_slashed hv

/-- Sybil recursion preserved under local blocklist revocation. -/
theorem blocklistedSelfRetainingStep_sybil_step
    {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α)
    {C : V → V → ℝ} (hC : RowSubStochastic C)
    {s t : V → ℝ} {sl A : Finset V}
    (ht0 : ∀ v, 0 ≤ t v) (hs_disjoint : ∀ a ∈ A, s a = 0) :
    subsetMass (blocklistedSelfRetainingStep γ α C s sl t) A ≤
      (γ + (1 - γ) * α) * subsetMass t A + (1 - γ) * α * attackFlow C t A := by
  have hbase := slashedDampedStep_sybil_step (sl := sl) hγ0 hγ1 hα0
    (selfRetainMat_rowSubStochastic (restrictMat_rowSubStochastic (sl := sl) hC))
    ht0 hs_disjoint
  have hflow_le :
      attackFlow (selfRetainMat (restrictMat sl C)) t A ≤ attackFlow C t A := by
    unfold attackFlow
    refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun a ha => ?_
    have hne : a ≠ b := by
      intro heq
      exact (Finset.mem_filter.mp hb).2 (heq ▸ ha)
    have hle : restrictMat sl C b a ≤ C b a := by
      unfold restrictMat
      split_ifs
      · exact hC.1 b a
      · exact le_rfl
    simp only [selfRetainMat, hne, ↓reduceIte, add_zero]
    exact mul_le_mul_of_nonneg_right hle (ht0 b)
  have hcoeff : 0 ≤ (1 - γ) * α := mul_nonneg (sub_nonneg.mpr hγ1) hα0
  have hmul := mul_le_mul_of_nonneg_left hflow_le hcoeff
  unfold blocklistedSelfRetainingStep
  linarith

end LocalBlocklist

end DRanking
