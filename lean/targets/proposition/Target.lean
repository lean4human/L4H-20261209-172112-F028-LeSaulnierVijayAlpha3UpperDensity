import Mathlib

/-- The entries at any three increasing positions fail the midpoint equation. -/
def leSaulnierVijayAvoidsThreeAP {ι : Type} [LT ι] (a : ι → ℕ) : Prop :=
  ∀ i j k : ι, i < j → j < k → a i + a k ≠ 2 * a j

/-- A finite or infinite enumeration of the set avoiding three-term progressions. -/
def leSaulnierVijayThreeFree (S : Set ℕ) : Prop :=
  (∃ (m : ℕ) (e : Fin m ≃ ↥S),
    leSaulnierVijayAvoidsThreeAP (fun i => (e i).val)) ∨
  (∃ e : ℕ ≃ ↥S,
    leSaulnierVijayAvoidsThreeAP (fun i => (e i).val))

/-- Upper asymptotic density using the positive cutoffs N = n + 1. -/
noncomputable def leSaulnierVijayUpperDensity (S : Set ℕ) : ℝ := by
  classical
  exact Filter.limsup
    (fun n : ℕ =>
      let N := n + 1
      (((Finset.Icc 1 N).filter (fun k => k ∈ S)).card : ℝ) / (N : ℝ))
    Filter.atTop

/-- The supremum of upper densities over 3-free sets of positive integers. -/
noncomputable def leSaulnierVijayAlphaThree : ℝ :=
  sSup {d : ℝ | ∃ S : Set ℕ,
    S ⊆ Set.Ioi (0 : ℕ) ∧ leSaulnierVijayThreeFree S ∧ d = leSaulnierVijayUpperDensity S}

/-- The upper-density clause of LeSaulnier and Vijay's conjecture. -/
def wishpool_target_prop : Prop :=
  leSaulnierVijayAlphaThree = (1 / 2 : ℝ)
