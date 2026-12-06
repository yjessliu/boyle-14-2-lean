import Boyle.Support

/-!
# Main theorem: negative answer to Boyle's Question 14.2

`ν` is not Haar measure: the cylinder `E = {x(0,0) = 1}` has `ν E ≤ Σ_k 2^{-(k+5)} = 1/16`, while
translation by the period-3 point `g ∈ X` (with `g(0,0) = 1`) maps `E` onto its complement.
-/

open MeasureTheory Finset

namespace Boyle

/-- A period-3 point of `X` with `g(0,0) = 1`. -/
def g3 : Z2 := fun v => if (v.1 - v.2) % 3 = 2 then 0 else 1

lemma g3_mem : g3 ∈ X := by
  intro i j
  simp only [g3]
  have h1 : (i + 1 - j) % 3 = ((i - j) % 3 + 1) % 3 := by omega
  have h2 : (i - (j + 1)) % 3 = ((i - j) % 3 + 2) % 3 := by omega
  rw [h1, h2]
  rcases (by omega : (i - j) % 3 = 0 ∨ (i - j) % 3 = 1 ∨ (i - j) % 3 = 2) with h | h | h <;>
    simp [h] <;> decide

lemma g3_zero : g3 (0, 0) = 1 := by decide

lemma measurableSet_E : MeasurableSet {x : Z2 | x (0, 0) = 1} :=
  measurableSet_eq_fun (measurable_pi_apply _) measurable_const

lemma nu_E_le : nu {x : Z2 | x (0, 0) = 1} ≤ (2⁻¹ : ENNReal) ^ 4 := by
  rw [nu, Measure.map_apply measurable_F measurableSet_E]
  have hsub : F ⁻¹' {x : Z2 | x (0, 0) = 1} ⊆ ⋃ k, {ω | y k ω (0, 0) ≠ 0} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    have : F ω (0, 0) = 0 := by
      unfold F; simp [h]
    rw [this] at hω; exact absurd hω (by decide)
  calc P (F ⁻¹' {x : Z2 | x (0, 0) = 1}) ≤ ∑' k, P {ω | y k ω (0, 0) ≠ 0} :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' k, dens k := tsum_le_tsum fun k => P_y_ne_zero k _
    _ = _ := tsum_dens

lemma nu_not_haar : ¬ IsHaar nu := by
  rintro ⟨_, _, hH⟩
  set E : Set Z2 := {x | x (0, 0) = 1}
  have h1 : nu Eᶜ = nu E := by
    conv_rhs => rw [← hH g3 g3_mem]
    rw [Measure.map_apply (by fun_prop) measurableSet_E]
    congr 1
    ext x
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Pi.add_apply, g3_zero]
    generalize x (0, 0) = u
    revert u; decide
  have h2 : nu E + nu Eᶜ = 1 := by rw [measure_add_measure_compl measurableSet_E, measure_univ]
  rw [h1] at h2
  have h3 := nu_E_le
  have h4 : nu E + nu E ≤ (2⁻¹ : ENNReal) ^ 4 + (2⁻¹) ^ 4 := add_le_add h3 h3
  rw [h2] at h4
  have h5 : (2⁻¹ : ENNReal) ^ 4 + (2⁻¹) ^ 4 = (2⁻¹) ^ 3 := by
    rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_mul]
  rw [h5] at h4
  have h6 : (2⁻¹ : ENNReal) ^ 3 < 1 := pow_lt_one₀ bot_le (ENNReal.inv_lt_one.2 (by norm_num))
    (by norm_num)
  exact absurd h4 (not_le.2 h6)

/-- **Boyle, OPSD (2008), Question 14.2 has a negative answer.** -/
theorem boyleClaim : BoyleClaim :=
  ⟨nu, inferInstance, nu_X, ⟨nu_shiftH, nu_shiftV⟩, nu_ergodic, nu_fullSupport, nu_not_haar⟩

end Boyle
