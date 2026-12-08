import Boyle.Conv

/-!
# Not Haar, and the entropy lower bound

* Not Haar: `μ{x(0,0) = 1} ≤ μ_E{…} + ν{…} ≤ 3/8 + 1/16`, while translation by the period-3 point
  `g3 ∈ X` swaps this cylinder with its complement, so an `X`-invariant measure gives it `1/2`.
* Entropy: every row word of length `n` (at the origin) has `μ`-mass `≤ 2^{-⌊n/2⌋}`, because in each
  of the four pieces of `μ_E` the word contains `⌊n/2⌋` sites carrying a uniform row word of Haar,
  and `μ(C) = ∫ μ_E(C - y) dν(y)`.  Then `H ≥ ⌊n/2⌋ log 2` (min-entropy bound), and
  `⌊n/2⌋/n → 1/2`.  Same for columns and `shiftV`.
-/

open MeasureTheory Finset Filter Topology

namespace Boyle

/-! ## Not Haar -/

lemma haarX_site (a b : ℤ) : haarX {y : Z2 | y (a, b) = 1} = 2⁻¹ := by
  have : {y : Z2 | y (a, b) = 1} = rowW a b 1 ⁻¹' {fun _ => 1} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; funext t; fin_cases t; simp [rowW, h]
    · intro h; have := congrFun h 0; simpa [rowW] using this
  rw [this, haarX_rowW]; simp

lemma muE_E : muE {x : Z2 | x (0, 0) = 1} = 4⁻¹ * (0 + 2⁻¹ + 2⁻¹ + 2⁻¹) := by
  simp only [muE, smul_apply, add_apply, smul_eq_mul, hp_apply _ _ measurableSet_E]
  congr 1
  have e00 : pc 0 0 ⁻¹' {x : Z2 | x (0, 0) = 1} = ∅ := by
    ext y; simp [pc, spread]
  have e10 : pc 1 0 ⁻¹' {x : Z2 | x (0, 0) = 1} = {y | y (0, 0) = 1} := by
    ext y; simp [pc, spread]
  have e01 : pc 0 1 ⁻¹' {x : Z2 | x (0, 0) = 1} = {y | y (0, 0) = 1} := by
    ext y; simp [pc, spread]
  have e11 : pc 1 1 ⁻¹' {x : Z2 | x (0, 0) = 1} = {y | y (0, 0) = 1} := by
    ext y; simp [pc, spread]
  rw [e00, e10, e01, e11, haarX_site, measure_empty]

lemma mu_E_le : mu {x : Z2 | x (0, 0) = 1} ≤ 4⁻¹ * (0 + 2⁻¹ + 2⁻¹ + 2⁻¹) + (2⁻¹ : ENNReal) ^ 4 := by
  rw [mu, Measure.map_apply measurable_addp measurableSet_E, ← muE_E]
  have hsub : addp ⁻¹' {x : Z2 | x (0, 0) = 1} ⊆
      {x : Z2 | x (0, 0) = 1} ×ˢ Set.univ ∪ Set.univ ×ˢ {x : Z2 | x (0, 0) = 1} := by
    rintro ⟨w, y⟩ h
    simp only [addp, Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply] at h
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and]
    revert h
    generalize w (0, 0) = A
    generalize y (0, 0) = B
    revert A B; decide
  calc (muE.prod nu) (addp ⁻¹' {x : Z2 | x (0, 0) = 1})
      ≤ (muE.prod nu) ({x : Z2 | x (0, 0) = 1} ×ˢ Set.univ) +
        (muE.prod nu) (Set.univ ×ˢ {x : Z2 | x (0, 0) = 1}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = muE {x : Z2 | x (0, 0) = 1} + nu {x : Z2 | x (0, 0) = 1} := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
    _ ≤ _ := add_le_add le_rfl nu_E_le

lemma mu_not_haar : ¬ IsHaar mu := by
  rintro ⟨_, _, hH⟩
  set E : Set Z2 := {x | x (0, 0) = 1}
  have h1 : mu Eᶜ = mu E := by
    conv_rhs => rw [← hH g3 g3_mem]
    rw [Measure.map_apply (by fun_prop) measurableSet_E]
    congr 1
    ext x
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Pi.add_apply, g3_zero]
    generalize x (0, 0) = u
    revert u; decide
  have h2 : mu E + mu Eᶜ = 1 := by rw [measure_add_measure_compl measurableSet_E, measure_univ]
  rw [h1] at h2
  have h3 := mu_E_le
  have h4 := add_le_add h3 h3
  rw [h2] at h4
  have hlt : (4 : ENNReal)⁻¹ * (0 + 2⁻¹ + 2⁻¹ + 2⁻¹) + (2⁻¹ : ENNReal) ^ 4 < 2⁻¹ := by
    rw [← ENNReal.toReal_lt_toReal (by simp [ENNReal.mul_eq_top]) (by simp)]
    rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top]) (by simp), ENNReal.toReal_mul,
      zero_add, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    simp
    norm_num
  have h6 := ENNReal.add_lt_add hlt hlt
  rw [ENNReal.inv_two_add_inv_two] at h6
  exact absurd h4 (not_le.2 h6)

/-! ## Min-entropy bound -/

lemma sum_real_fibres (μ : Measure Z2) [IsProbabilityMeasure μ] {β : Type*} [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (g : Z2 → β) (hg : Measurable g) :
    ∑ b : β, μ.real (g ⁻¹' {b}) = 1 := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun b _ => measure_ne_top _ _),
    sum_measure_preimage_singleton _ (fun b _ => hg (measurableSet_singleton b))]
  simp

lemma partEnt_ge (μ : Measure Z2) [IsProbabilityMeasure μ] {β : Type*} [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (g : Z2 → β) (hg : Measurable g) (m : ℕ)
    (hb : ∀ b, μ (g ⁻¹' {b}) ≤ (2 ^ m)⁻¹) : (m : ℝ) * Real.log 2 ≤ partEnt μ g := by
  have key : ∀ b, μ.real (g ⁻¹' {b}) * ((m : ℝ) * Real.log 2) ≤
      Real.negMulLog (μ.real (g ⁻¹' {b})) := by
    intro b
    set p := μ.real (g ⁻¹' {b})
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hp1 : p ≤ ((2 : ℝ) ^ m)⁻¹ := by
      have := ENNReal.toReal_mono (by simp) (hb b)
      simpa [p, Measure.real, ENNReal.toReal_inv] using this
    rcases hp0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.negMulLog, neg_mul, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hp0
      have := Real.log_le_log h hp1
      rw [Real.log_inv, Real.log_pow] at this
      linarith
  calc (m : ℝ) * Real.log 2 = ∑ b : β, μ.real (g ⁻¹' {b}) * ((m : ℝ) * Real.log 2) := by
        rw [← Finset.sum_mul, sum_real_fibres μ g hg, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun b _ => key b

/-! ## Liminf of `⌊n/2⌋ log 2 / n` -/

lemma tendsto_half : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) * Real.log 2 / n) atTop
    (𝓝 (Real.log 2 / 2)) := by
  have hl : Tendsto (fun n : ℕ => (1 / 2 - (n : ℝ)⁻¹ / 2) * Real.log 2) atTop
      (𝓝 (Real.log 2 / 2)) := by
    have := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)).mul_const (Real.log 2)
    convert this using 2; ring
  have hu : Tendsto (fun _ : ℕ => Real.log 2 / 2) atTop (𝓝 (Real.log 2 / 2)) :=
    tendsto_const_nhds
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n - 1 ≤ 2 * (n / 2) := by omega
      have h' : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hn] at h'; push_cast at h'; linarith
    rw [le_div_iff₀ hn']
    have : (1 / 2 - (n : ℝ)⁻¹ / 2) * n = ((n : ℝ) - 1) / 2 := by field_simp
    nlinarith [this]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have h' : ((2 * (n / 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at h'; linarith
    rw [div_le_iff₀ hn']
    nlinarith

/-- If the `n`-th partition entropy is at least `⌊n/2⌋ log 2`, the relative entropy is at least
`½ log 2`. -/
lemma entRel_ge (μ : Measure Z2) (T : Z2 → Z2) {k : ℕ} (f : Z2 → Fin k)
    (h : ∀ n, ((n / 2 : ℕ) : ℝ) * Real.log 2 ≤ partEnt μ (itinerary T f n)) :
    ENNReal.ofReal (Real.log 2 / 2) ≤ entRel μ T f := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (((n / 2 : ℕ) : ℝ) * Real.log 2 / n)) atTop
      (𝓝 (ENNReal.ofReal (Real.log 2 / 2))) := ENNReal.tendsto_ofReal tendsto_half
  rw [← ht.liminf_eq, entRel]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg n))

/-! ## Row and column words under `μ_E` and `μ` -/

/-- Row-word bound on one piece: the row word of `pc c d y` of length `n` at the origin contains
the row word of `y` of length `⌊n/2⌋` at sites `2t + e`. -/
lemma hp_rowW_le (c d : ℤ) (e : ℕ) (he : e ≤ 1)
    (hspec : ∀ (y : Z2) (t : ℕ), pc c d y ((2 * t + e : ℕ), 0) = y (t, 0))
    (n : ℕ) (w : Fin n → ZMod 2) : hp c d (rowW 0 0 n ⁻¹' {w}) ≤ (2 ^ (n / 2))⁻¹ := by
  rw [hp_apply _ _ (measurable_rowW 0 0 n (measurableSet_singleton w))]
  set w' : Fin (n / 2) → ZMod 2 := fun t => w ⟨2 * t + e, by have := t.2; omega⟩
  rw [← haarX_rowW 0 0 (n / 2) w']
  refine measure_mono fun y hy => ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
  funext t
  have := congrFun hy ⟨2 * t + e, by have := t.2; omega⟩
  simp only [rowW, zero_add] at this ⊢
  rw [← hspec y t]; exact this

lemma hp_colW_le (c d : ℤ) (e : ℕ) (he : e ≤ 1)
    (hspec : ∀ (y : Z2) (t : ℕ), pc c d y (0, (2 * t + e : ℕ)) = y (0, t))
    (n : ℕ) (w : Fin n → ZMod 2) : hp c d (colW 0 0 n ⁻¹' {w}) ≤ (2 ^ (n / 2))⁻¹ := by
  have hm : Measurable (colW 0 0 n) := by unfold colW; fun_prop
  rw [hp_apply _ _ (hm (measurableSet_singleton w))]
  set w' : Fin (n / 2) → ZMod 2 := fun t => w ⟨2 * t + e, by have := t.2; omega⟩
  rw [← haarX_colW 0 0 (n / 2) w']
  refine measure_mono fun y hy => ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
  funext t
  have := congrFun hy ⟨2 * t + e, by have := t.2; omega⟩
  simp only [colW, zero_add] at this ⊢
  rw [← hspec y t]; exact this

lemma spread_gen (y : Z2) (a b : ℤ) (h : ¬ (a % 2 = 0 ∧ b % 2 = 0)) :
    spread y (a, b) = y (a / 2, b / 2) := by
  unfold spread; simp only [h, ite_false]

lemma spread_odd (y : Z2) (t b : ℤ) : spread y (2 * t + 1, b) = y (t, b / 2) := by
  unfold spread
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [h1, h2]

lemma spread_odd' (y : Z2) (a t : ℤ) : spread y (a, 2 * t + 1) = y (a / 2, t) := by
  unfold spread
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [h1, h2]

lemma four_le (c : ENNReal) (a b d e : ENNReal) (ha : a ≤ c) (hb : b ≤ c) (hd : d ≤ c)
    (he : e ≤ c) : (4 : ENNReal)⁻¹ * (a + b + d + e) ≤ c := by
  calc (4 : ENNReal)⁻¹ * (a + b + d + e) ≤ 4⁻¹ * (c + c + c + c) := by gcongr
    _ = c := by
      rw [show c + c + c + c = 4 * c by ring, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma muE_rowW_le (n : ℕ) (w : Fin n → ZMod 2) : muE (rowW 0 0 n ⁻¹' {w}) ≤ (2 ^ (n / 2))⁻¹ := by
  simp only [muE, smul_apply, add_apply, smul_eq_mul]
  refine four_le _ _ _ _ _ (hp_rowW_le 0 0 1 le_rfl (fun y t => ?_) n w)
    (hp_rowW_le 1 0 0 zero_le_one (fun y t => ?_) n w)
    (hp_rowW_le 0 1 0 zero_le_one (fun y t => ?_) n w)
    (hp_rowW_le 1 1 0 zero_le_one (fun y t => ?_) n w)
  all_goals
    simp only [pc]
    rw [spread_gen _ _ _ (by omega)]
    congr 1; ext <;> (try simp) <;> omega

lemma muE_colW_le (n : ℕ) (w : Fin n → ZMod 2) : muE (colW 0 0 n ⁻¹' {w}) ≤ (2 ^ (n / 2))⁻¹ := by
  simp only [muE, smul_apply, add_apply, smul_eq_mul]
  refine four_le _ _ _ _ _ (hp_colW_le 0 0 1 le_rfl (fun y t => ?_) n w)
    (hp_colW_le 1 0 0 zero_le_one (fun y t => ?_) n w)
    (hp_colW_le 0 1 0 zero_le_one (fun y t => ?_) n w)
    (hp_colW_le 1 1 0 zero_le_one (fun y t => ?_) n w)
  all_goals
    simp only [pc]
    rw [spread_gen _ _ _ (by omega)]
    congr 1; ext <;> (try simp) <;> omega

/-- `μ(C) ≤ sup_y μ_E(C - y)` for word cylinders of a linear word map. -/
lemma mu_word_le (n : ℕ) (word : Z2 → (Fin n → ZMod 2)) (hword : Measurable word)
    (hadd : ∀ a b, word (a + b) = word a + word b) (c : ENNReal)
    (hE : ∀ w, muE (word ⁻¹' {w}) ≤ c) (w : Fin n → ZMod 2) : mu (word ⁻¹' {w}) ≤ c := by
  have hs : MeasurableSet (word ⁻¹' {w}) := hword (measurableSet_singleton w)
  rw [mu, Measure.map_apply measurable_addp hs, Measure.prod_apply_symm (measurable_addp hs)]
  calc ∫⁻ y, muE ((fun x => (x, y)) ⁻¹' (addp ⁻¹' (word ⁻¹' {w}))) ∂nu ≤ ∫⁻ _, c ∂nu := by
        refine lintegral_mono fun y => ?_
        have : (fun x => (x, y)) ⁻¹' (addp ⁻¹' (word ⁻¹' {w})) = word ⁻¹' {w - word y} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, addp, hadd]
          exact eq_sub_iff_add_eq.symm
        rw [this]; exact hE _
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-! ## The entropy bounds -/

/-- The partition by the symbol at the origin (`ZMod 2 = Fin 2`). -/
def f00 : Z2 → Fin 2 := fun x => x (0, 0)

lemma measurable_f00 : Measurable f00 := measurable_pi_apply _

lemma itinerary_H (n : ℕ) : itinerary shiftH f00 n = rowW 0 0 n := by
  funext x i
  simp [itinerary, f00, rowW, iterate_shiftH_apply]
  rfl

lemma itinerary_V (n : ℕ) : itinerary shiftV f00 n = colW 0 0 n := by
  funext x i
  simp [itinerary, f00, colW, iterate_shiftV_apply]
  rfl

lemma mu_entropy_H : ENNReal.ofReal (Real.log 2 / 2) ≤ ksEntropy mu shiftH := by
  refine le_trans ?_ (le_iSup_of_le 2 (le_iSup_of_le f00 (le_iSup_of_le measurable_f00 le_rfl)))
  refine entRel_ge mu shiftH f00 fun n => ?_
  rw [itinerary_H]
  exact partEnt_ge mu _ (measurable_rowW 0 0 n) _ fun w =>
    mu_word_le n _ (measurable_rowW 0 0 n) (fun _ _ => rfl) _ (muE_rowW_le n) w

lemma mu_entropy_V : ENNReal.ofReal (Real.log 2 / 2) ≤ ksEntropy mu shiftV := by
  refine le_trans ?_ (le_iSup_of_le 2 (le_iSup_of_le f00 (le_iSup_of_le measurable_f00 le_rfl)))
  refine entRel_ge mu shiftV f00 fun n => ?_
  rw [itinerary_V]
  have hm : Measurable (colW 0 0 n) := by unfold colW; fun_prop
  exact partEnt_ge mu _ hm _ fun w =>
    mu_word_le n _ hm (fun _ _ => rfl) _ (muE_colW_le n) w

end Boyle
