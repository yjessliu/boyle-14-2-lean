import Mathlib

/-!
# Statement: Boyle, "Open problems in symbolic dynamics" (2008), Question 14.2

> Is Haar measure the only invariant ergodic Borel probability on X with full support?

Here `X ⊆ {0,1}^{ℤ²}` is Ledrappier's three-dot shift (Boyle's convention):
`x(i,j) + x(i+1,j) + x(i,j+1) = 0` for all `i, j`, with the `ℤ²`-action by translations.

We state the NEGATIVE answer: there is a Borel probability measure on `X`, invariant under both
shifts, ergodic for the `ℤ²`-action, with full support, which is not Haar measure.

The measure lives on the ambient space `ℤ × ℤ → ZMod 2` (product σ-algebra = Borel σ-algebra of the
product topology) and gives mass `1` to `X`.  All definitions are meant to be read by a reviewer.
-/

open MeasureTheory

namespace Boyle

/-- Configurations on the lattice `ℤ²` with values in `𝔽₂ = ZMod 2`. -/
abbrev Z2 := ℤ × ℤ → ZMod 2

/-- Ledrappier's three-dot shift, in Boyle's convention. -/
def X : Set Z2 := {x | ∀ i j : ℤ, x (i, j) + x (i + 1, j) + x (i, j + 1) = 0}

/-- Horizontal shift `(σ_{(1,0)} x)(i,j) = x(i+1,j)`. -/
def shiftH (x : Z2) : Z2 := fun v => x (v.1 + 1, v.2)

/-- Vertical shift `(σ_{(0,1)} x)(i,j) = x(i,j+1)`. -/
def shiftV (x : Z2) : Z2 := fun v => x (v.1, v.2 + 1)

/-- Invariance under the `ℤ²`-action (both generators; they are invertible). -/
def IsInvariant (μ : Measure Z2) : Prop := μ.map shiftH = μ ∧ μ.map shiftV = μ

/-- Ergodicity for the `ℤ²`-action: every Borel set invariant under both shifts is null or conull. -/
def IsErgodic (μ : Measure Z2) : Prop :=
  ∀ A : Set Z2, MeasurableSet A → shiftH ⁻¹' A = A → shiftV ⁻¹' A = A → μ A = 0 ∨ μ A = 1

/-- Full support on `X`: every nonempty cylinder of `X` (prescribed values on a finite set `S` of
sites, agreeing with some point `x₀ ∈ X`) has positive mass. -/
def HasFullSupport (μ : Measure Z2) : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (x₀ : Z2), x₀ ∈ X → 0 < μ {x | ∀ v ∈ S, x v = x₀ v}

/-- Haar measure of the compact group `X` (addition is pointwise): a probability measure on `X`
invariant under translation by every element of `X`.  Soundness of `¬ IsHaar μ ⇒ μ ≠ Haar` uses
only that Haar measure is `X`-invariant; by uniqueness it is the only such measure.  We never need
its existence. -/
def IsHaar (μ : Measure Z2) : Prop :=
  IsProbabilityMeasure μ ∧ μ X = 1 ∧ ∀ g ∈ X, μ.map (· + g) = μ

/-- **Negative answer to Boyle's Question 14.2.** -/
def BoyleClaim : Prop :=
  ∃ μ : Measure Z2, IsProbabilityMeasure μ ∧ μ X = 1 ∧ IsInvariant μ ∧ IsErgodic μ ∧
    HasFullSupport μ ∧ ¬ IsHaar μ

/-! ## Sanity checks -/

/-- The product σ-algebra on `Z2` is the Borel σ-algebra of the product topology. -/
example : BorelSpace Z2 := inferInstance

example : CompactSpace Z2 := inferInstance

/-- `X` is a Borel set. -/
example : MeasurableSet X := by
  have : X = ⋂ i : ℤ, ⋂ j : ℤ, {x : Z2 | x (i, j) + x (i + 1, j) + x (i, j + 1) = 0} := by
    ext x; simp [X]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- The maps used with `Measure.map` are measurable (otherwise `map` would silently be `0`). -/
example : Measurable shiftH := by unfold shiftH; fun_prop
example : Measurable shiftV := by unfold shiftV; fun_prop
example (g : Z2) : Measurable (· + g : Z2 → Z2) := by fun_prop

/-- `X` is closed (so a Borel probability on `X` is the same as one on `Z2` with `μ X = 1`). -/
example : IsClosed X := by
  have : X = ⋂ i : ℤ, ⋂ j : ℤ, {x : Z2 | x (i, j) + x (i + 1, j) + x (i, j + 1) = 0} := by
    ext x; simp [X]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const

/-- `X` is a subgroup: closed under addition. -/
example (x y : Z2) (hx : x ∈ X) (hy : y ∈ X) : x + y ∈ X := by
  intro i j
  have := hx i j; have := hy i j
  simp only [Pi.add_apply]; linear_combination hx i j + hy i j

/-- The zero configuration is in `X`, and the all-ones configuration is not. -/
example : (0 : Z2) ∈ X := fun i j => by simp
example : (fun _ => 1 : Z2) ∉ X := fun h => by have := h 0 0; revert this; decide

/-- A period-3 point of `X` with `g(0,0) = 1`: rows `…110110…`, each row shifted. -/
example : (fun v : ℤ × ℤ => if (v.1 - v.2) % 3 = 2 then (0 : ZMod 2) else 1) ∈ X := by
  intro i j
  have h1 : (i + 1 - j) % 3 = ((i - j) % 3 + 1) % 3 := by omega
  have h2 : (i - (j + 1)) % 3 = ((i - j) % 3 + 2) % 3 := by omega
  simp only
  rw [h1, h2]
  rcases (by omega : (i - j) % 3 = 0 ∨ (i - j) % 3 = 1 ∨ (i - j) % 3 = 2) with h | h | h <;>
    simp [h] <;> decide

/-- Shifts act as expected. -/
example : shiftH (fun v => if v = (1, 0) then 1 else 0) (0, 0) = 1 := by simp [shiftH]
example : shiftV (fun v => if v = (0, 1) then 1 else 0) (0, 0) = 1 := by simp [shiftV]

/-- The point mass at `0` is invariant but has no full support: the cylinder `{x(0,0) = 1}` is a
nonempty cylinder of `X` (it contains the period-3 point above) of mass `0`. -/
example : (Measure.dirac (0 : Z2)) {x | x (0, 0) = 1} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_eq_fun (by fun_prop) measurable_const)]; simp

end Boyle
