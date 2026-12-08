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

/-! ## Positive-entropy strengthening

The definitions below are used only by `BoylePosEntClaim`; `BoyleClaim` above is unchanged. -/

/-- Shannon entropy (natural logarithm) of the finite partition of `Z2` into the level sets of
`g : Z2 → β` (`β` finite): `H_μ(g) = Σ_b -μ(g⁻¹ b) log μ(g⁻¹ b)`.  Empty level sets contribute `0`. -/
noncomputable def partEnt (μ : Measure Z2) {β : Type*} [Fintype β] (g : Z2 → β) : ℝ :=
  ∑ b : β, Real.negMulLog (μ.real (g ⁻¹' {b}))

/-- The `n`-step itinerary `x ↦ (f x, f (T x), …, f (T^{n-1} x))`.  If `f` labels the cells of a
finite partition `P`, the level sets of `itinerary T f n` are exactly the cells of
`P ∨ T⁻¹P ∨ … ∨ T^{-(n-1)}P`. -/
def itinerary (T : Z2 → Z2) {α : Type*} (f : Z2 → α) (n : ℕ) (x : Z2) : Fin n → α :=
  fun i => f (T^[i] x)

/-- Entropy of `T` relative to the partition labelled by `f : Z2 → Fin k`:
`h_μ(T, P) = liminf_n (1/n) H_μ(P ∨ T⁻¹P ∨ … ∨ T^{-(n-1)}P)`.  (For `T`-invariant `μ` the limit
exists by subadditivity, so this is the usual limit; we use `liminf`, in `ℝ≥0∞`, so that the
definition is total.) -/
noncomputable def entRel (μ : Measure Z2) (T : Z2 → Z2) {k : ℕ} (f : Z2 → Fin k) : ENNReal :=
  Filter.liminf (fun n : ℕ => ENNReal.ofReal (partEnt μ (itinerary T f n) / n)) Filter.atTop

/-- **Kolmogorov–Sinai (measure-theoretic) entropy** of `T` w.r.t. `μ`: the supremum of `entRel`
over all finite measurable partitions (a partition into at most `k` cells is labelled by a measurable
`f : Z2 → Fin k`). -/
noncomputable def ksEntropy (μ : Measure Z2) (T : Z2 → Z2) : ENNReal :=
  ⨆ (k : ℕ) (f : Z2 → Fin k) (_ : Measurable f), entRel μ T f

/-- **Positive-entropy strengthening of the negative answer to Question 14.2**: a Borel probability
on `X`, invariant under both shifts, ergodic for the `ℤ²`-action, with full support, not Haar, whose
entropy for each of the two shifts is at least `½ log 2`. -/
def BoylePosEntClaim : Prop :=
  ∃ μ : Measure Z2, IsProbabilityMeasure μ ∧ μ X = 1 ∧ IsInvariant μ ∧ IsErgodic μ ∧
    HasFullSupport μ ∧ ¬ IsHaar μ ∧
    ENNReal.ofReal (Real.log 2 / 2) ≤ ksEntropy μ shiftH ∧
    ENNReal.ofReal (Real.log 2 / 2) ≤ ksEntropy μ shiftV

/-! ### Sanity checks for the entropy definition -/

/-- The itinerary of the shift under the partition by `x(0,0)` reads row `0`. -/
example (x : Z2) (n : ℕ) (i : Fin n) :
    itinerary shiftH (fun x : Z2 => x (0, 0)) n x i = x (i, 0) := by
  simp only [itinerary]
  induction (i : ℕ) generalizing x with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih]; simp [shiftH]

/-- A point mass has zero entropy (every cell has mass `0` or `1`). -/
example : ksEntropy (Measure.dirac 0) shiftH = 0 := by
  refine le_antisymm (iSup_le fun k => iSup_le fun f => iSup_le fun _ => ?_) bot_le
  have h : ∀ n, partEnt (Measure.dirac (0 : Z2)) (itinerary shiftH f n) = 0 := by
    intro n
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [Measure.real, Measure.dirac_apply, Set.indicator]
    split_ifs <;> simp
  simp [entRel, h]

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
