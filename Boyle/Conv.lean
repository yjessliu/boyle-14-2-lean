import Boyle.Haar

/-!
# The measure `μ = μ_E ∗ ν`

* `spread y` (= `ι y`): `0` at sites with both coordinates even, `y (⌊a/2⌋, ⌊b/2⌋)` elsewhere.
  It maps `X` into `Y⁰ = {x ∈ X : x = 0 on 2ℤ²}`.
* `pc c d y = spread y (· + (c, d))`, `c, d ∈ {0,1}`: the four spread copies (`Y^v`, `v = (c,d)`).
* `muE = ¼ Σ_v (haarX).map (pc v)` (average of Haar on the four `Y^v`).
* `mu = (muE × nu).map (+)`: the law of `W + Y`, `W ~ muE`, `Y ~ nu` independent.
-/

open MeasureTheory Finset

namespace Boyle

/-- The spreading map `ι`. -/
def spread (y : Z2) : Z2 := fun p => if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then 0 else y (p.1 / 2, p.2 / 2)

/-- The four spread copies. -/
def pc (c d : ℤ) (y : Z2) : Z2 := fun p => spread y (p.1 + c, p.2 + d)

lemma measurable_spread : Measurable spread := by
  refine measurable_pi_iff.2 fun p => ?_
  unfold spread
  by_cases h : p.1 % 2 = 0 ∧ p.2 % 2 = 0
  · simp only [h, and_self, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact measurable_pi_apply _

lemma measurable_pc (c d : ℤ) : Measurable (pc c d) :=
  measurable_pi_iff.2 fun p => (measurable_pi_apply _).comp measurable_spread

lemma zz (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

lemma spread_mem {y : Z2} (hy : y ∈ X) : spread y ∈ X := by
  intro i j
  unfold spread
  simp only
  rcases Int.emod_two_eq_zero_or_one i with hi | hi <;>
    rcases Int.emod_two_eq_zero_or_one j with hj | hj
  · have h1 : (i + 1) % 2 = 1 := by omega
    have h2 : (j + 1) % 2 = 1 := by omega
    have h3 : (i + 1) / 2 = i / 2 := by omega
    have h4 : (j + 1) / 2 = j / 2 := by omega
    simp [hi, hj, h1, h2, h3, h4, zz]
  · have h1 : (i + 1) % 2 = 1 := by omega
    have h2 : (j + 1) % 2 = 0 := by omega
    have h3 : (i + 1) / 2 = i / 2 := by omega
    simp [hi, hj, h1, h2, h3, zz]
  · have h1 : (i + 1) % 2 = 0 := by omega
    have h2 : (j + 1) % 2 = 1 := by omega
    have h4 : (j + 1) / 2 = j / 2 := by omega
    simp [hi, hj, h1, h2, h4, zz]
  · have h1 : (i + 1) % 2 = 0 := by omega
    have h2 : (j + 1) % 2 = 0 := by omega
    have h3 : (i + 1) / 2 = i / 2 + 1 := by omega
    have h4 : (j + 1) / 2 = j / 2 + 1 := by omega
    simp [hi, hj, h1, h2, h3, h4]
    exact hy _ _

lemma pc_mem (c d : ℤ) {y : Z2} (hy : y ∈ X) : pc c d y ∈ X := by
  intro i j
  have := spread_mem hy (i + c) (j + d)
  simp only [pc]
  rwa [add_right_comm i 1 c, add_right_comm j 1 d]

/-- `σ_{2 e₁} ∘ ι = ι ∘ σ_{e₁}` and `σ_{2 e₂} ∘ ι = ι ∘ σ_{e₂}`. -/
lemma spread_two_H (y : Z2) (p : ℤ × ℤ) : spread y (p.1 + 2, p.2) = spread (shiftH y) p := by
  unfold spread shiftH
  have h1 : (p.1 + 2) % 2 = p.1 % 2 := by omega
  have h2 : (p.1 + 2) / 2 = p.1 / 2 + 1 := by omega
  simp [h1, h2]

lemma spread_two_V (y : Z2) (p : ℤ × ℤ) : spread y (p.1, p.2 + 2) = spread (shiftV y) p := by
  unfold spread shiftV
  have h1 : (p.2 + 2) % 2 = p.2 % 2 := by omega
  have h2 : (p.2 + 2) / 2 = p.2 / 2 + 1 := by omega
  simp [h1, h2]

lemma shiftH_pc0 (d : ℤ) : shiftH ∘ pc 0 d = pc 1 d := by
  funext y p; simp [shiftH, pc, add_comm]

lemma shiftH_pc1 (d : ℤ) : shiftH ∘ pc 1 d = pc 0 d ∘ shiftH := by
  funext y p
  simp only [Function.comp, shiftH, pc, add_zero]
  rw [← spread_two_H]; congr 2; ring

lemma shiftV_pc0 (c : ℤ) : shiftV ∘ pc c 0 = pc c 1 := by
  funext y p; simp [shiftV, pc, add_comm]

lemma shiftV_pc1 (c : ℤ) : shiftV ∘ pc c 1 = pc c 0 ∘ shiftV := by
  funext y p
  simp only [Function.comp, shiftV, pc, add_zero]
  rw [← spread_two_V]; congr 2; ring

/-- One spread copy of Haar. -/
noncomputable def hp (c d : ℤ) : Measure Z2 := haarX.map (pc c d)

/-- **`μ_E`**: the average of Haar measure on the four sets `Y^v`. -/
noncomputable def muE : Measure Z2 := (4 : ENNReal)⁻¹ • (hp 0 0 + hp 1 0 + hp 0 1 + hp 1 1)

lemma hp_apply (c d : ℤ) {s : Set Z2} (hs : MeasurableSet s) : hp c d s = haarX (pc c d ⁻¹' s) :=
  Measure.map_apply (measurable_pc c d) hs

lemma hp_X (c d : ℤ) : hp c d X = 1 := by
  rw [hp_apply _ _ measurableSet_X]
  refine le_antisymm prob_le_one ?_
  rw [← haarX_X]
  exact measure_mono fun y hy => pc_mem c d hy

lemma hp_univ (c d : ℤ) : hp c d Set.univ = 1 := by
  rw [hp_apply _ _ MeasurableSet.univ, Set.preimage_univ, measure_univ]

lemma four_inv_mul : (4 : ENNReal)⁻¹ * (1 + 1 + 1 + 1) = 1 := by
  rw [show (1 + 1 + 1 + 1 : ENNReal) = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : IsProbabilityMeasure muE := ⟨by
  simp only [muE, smul_apply, add_apply, hp_univ, smul_eq_mul, four_inv_mul]⟩

lemma muE_X : muE X = 1 := by
  simp only [muE, smul_apply, add_apply, hp_X, smul_eq_mul, four_inv_mul]

lemma hp_map_comp (c d : ℤ) (f : Z2 → Z2) (hf : Measurable f) :
    (hp c d).map f = haarX.map (f ∘ pc c d) := by
  rw [hp, Measure.map_map hf (measurable_pc c d)]

lemma muE_shiftH : muE.map shiftH = muE := by
  have h0 : ∀ d, (hp 0 d).map shiftH = hp 1 d := fun d => by
    rw [hp_map_comp _ _ _ measurable_shiftH, shiftH_pc0]; rfl
  have h1 : ∀ d, (hp 1 d).map shiftH = hp 0 d := fun d => by
    rw [hp_map_comp _ _ _ measurable_shiftH, shiftH_pc1, ← Measure.map_map (measurable_pc 0 d)
      measurable_shiftH, haarX_shiftH]; rfl
  rw [muE, Measure.map_smul _ measurable_shiftH.aemeasurable]
  simp only [Measure.map_add _ _ measurable_shiftH, h0, h1]
  congr 1; abel

lemma muE_shiftV : muE.map shiftV = muE := by
  have h0 : ∀ c, (hp c 0).map shiftV = hp c 1 := fun c => by
    rw [hp_map_comp _ _ _ measurable_shiftV, shiftV_pc0]; rfl
  have h1 : ∀ c, (hp c 1).map shiftV = hp c 0 := fun c => by
    rw [hp_map_comp _ _ _ measurable_shiftV, shiftV_pc1, ← Measure.map_map (measurable_pc c 0)
      measurable_shiftV, haarX_shiftV]; rfl
  rw [muE, Measure.map_smul _ measurable_shiftV.aemeasurable]
  simp only [Measure.map_add _ _ measurable_shiftV, h0, h1]
  congr 1; abel

/-! ## The convolution -/

/-- Addition `Z2 × Z2 → Z2`. -/
def addp (p : Z2 × Z2) : Z2 := p.1 + p.2

lemma measurable_addp : Measurable addp := by unfold addp; fun_prop

/-- **The measure `μ`**: law of `W + Y`, `W ~ μ_E`, `Y ~ ν` independent. -/
noncomputable def mu : Measure Z2 := (muE.prod nu).map addp

instance : IsProbabilityMeasure mu :=
  (Measure.isProbabilityMeasure_map_iff measurable_addp.aemeasurable).2 inferInstance

lemma mu_X : mu X = 1 := by
  refine le_antisymm prob_le_one ?_
  rw [mu, Measure.map_apply measurable_addp measurableSet_X]
  calc (1 : ENNReal) = muE X * nu X := by rw [muE_X, nu_X, one_mul]
    _ = (muE.prod nu) (X ×ˢ X) := (Measure.prod_prod _ _).symm
    _ ≤ _ := measure_mono fun p hp => (XS.add_mem hp.1 hp.2 : p.1 + p.2 ∈ X)

lemma mu_map_of (f : Z2 → Z2) (hf : Measurable f) (hadd : ∀ a b, f (a + b) = f a + f b)
    (h1 : muE.map f = muE) (h2 : nu.map f = nu) : mu.map f = mu := by
  rw [mu, Measure.map_map hf measurable_addp]
  have : f ∘ addp = addp ∘ Prod.map f f := by funext p; simp [addp, hadd]
  rw [this, ← Measure.map_map measurable_addp (hf.prodMap hf), ← Measure.map_prod_map _ _ hf hf,
    h1, h2]

lemma mu_shiftH : mu.map shiftH = mu :=
  mu_map_of shiftH measurable_shiftH (fun _ _ => rfl) muE_shiftH nu_shiftH

lemma mu_shiftV : mu.map shiftV = mu :=
  mu_map_of shiftV measurable_shiftV (fun _ _ => rfl) muE_shiftV nu_shiftV

/-! ## Full support -/

lemma mu_fullSupport : HasFullSupport mu := by
  intro S x₀ hx₀
  set C : Set Z2 := {x | ∀ v ∈ S, x v = x₀ v}
  have hC : MeasurableSet C := by
    have : C = ⋂ v ∈ S, {x : Z2 | x v = x₀ v} := by ext x; simp [C]
    rw [this]
    exact Finset.measurableSet_biInter _ fun v _ =>
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hC' : MeasurableSet (addp ⁻¹' C) := measurable_addp hC
  rw [mu, Measure.map_apply measurable_addp hC, Measure.prod_apply hC']
  have hfib : ∀ w ∈ X, 0 < nu (Prod.mk w ⁻¹' (addp ⁻¹' C)) := by
    intro w hw
    have hm : x₀ - w ∈ X := XS.sub_mem hx₀ hw
    have := nu_fullSupport S (x₀ - w) hm
    convert this using 2
    ext y
    simp only [C, addp, Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply]
    refine forall₂_congr fun v _ => ?_
    constructor
    · intro h; rw [← h]; ring
    · intro h; rw [h]; ring
  by_contra hcon
  rw [not_lt, nonpos_iff_eq_zero, lintegral_eq_zero_iff (measurable_measure_prodMk_left hC')]
    at hcon
  have hae : ∀ᵐ w ∂muE, w ∈ X :=
    (ae_iff).2 ((prob_compl_eq_zero_iff measurableSet_X).2 muE_X)
  have : ∀ᵐ w ∂muE, False := by
    filter_upwards [hcon, hae] with w h1 h2
    exact (hfib w h2).ne' h1
  simpa using (ae_iff.1 this)

end Boyle
