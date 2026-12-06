import Boyle.Statement
import Boyle.Torus

/-!
# The measure `ν = law of Σ_k y_k`

* `mE k` = the `(3k+21)`-th prime, `per k = 2^{mE k} - 1` (pairwise coprime);
* `Ω = Π_k (ZMod (per k))²` with the product `P` of uniform measures;
* `y k ω` = the Sierpinski torus of period `per k`, translated by `ω k`;
* `F ω = Σᶠ_k y k ω` (a `finsum`, which is `0` where the support is infinite), `ν = P.map F`.
-/

open MeasureTheory Finset Filter

namespace Boyle

/-- Exponents: the `(3k+21)`-th prime. -/
noncomputable def mE (k : ℕ) : ℕ := Nat.nth Nat.Prime (3 * k + 21)

/-- Periods `2^{mE k} - 1`. -/
noncomputable def per (k : ℕ) : ℕ := 2 ^ mE k - 1

lemma mE_strictMono : StrictMono mE :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (by intro a b h; simp only; omega)

lemma mE_ge (k : ℕ) : 3 * k + 21 ≤ mE k :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _

lemma mE_prime (k : ℕ) : (mE k).Prime := Nat.prime_nth_prime _

lemma two_le_mE (k : ℕ) : 2 ≤ mE k := by have := mE_ge k; omega

lemma per_ge (k : ℕ) : 3 ≤ per k := p_ge_three rfl (two_le_mE k)

instance (k : ℕ) : NeZero (per k) := ⟨by have := per_ge k; omega⟩

lemma per_coprime {k l : ℕ} (h : k ≠ l) : Nat.Coprime (per k) (per l) := by
  unfold Nat.Coprime per
  rw [Nat.pow_sub_one_gcd_pow_sub_one]
  have : Nat.gcd (mE k) (mE l) = 1 :=
    (Nat.coprime_primes (mE_prime k) (mE_prime l)).2 (mE_strictMono.injective.ne h)
  rw [this]; rfl

/-- The `k`-th coordinate group. -/
abbrev G (k : ℕ) := ZMod (per k) × ZMod (per k)

/-- The probability space. -/
abbrev Ω := ∀ k, G k

/-- Uniform probability on `G k`. -/
noncomputable def unif (k : ℕ) : Measure (G k) :=
  ((Fintype.card (G k) : ENNReal))⁻¹ • Measure.count

instance (k : ℕ) : IsProbabilityMeasure (unif k) := by
  constructor
  rw [unif, smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- The product measure on `Ω`. -/
noncomputable def P : Measure Ω := Measure.infinitePi unif

/-- The `k`-th torus, translated by `ω k`. -/
noncomputable def y (k : ℕ) (ω : Ω) (v : ℤ × ℤ) : ZMod 2 :=
  torus (per k) ((v.1 : ZMod (per k)) + (ω k).1) ((v.2 : ZMod (per k)) + (ω k).2)

/-- The sum of all tori (`finsum`: `0` where infinitely many are nonzero). -/
noncomputable def F (ω : Ω) : Z2 := fun v => ∑ᶠ k, y k ω v

/-- **The measure.** -/
noncomputable def nu : Measure Z2 := P.map F


/-! ## Elementary facts about `X`, shifts -/

lemma measurableSet_X : MeasurableSet X := by
  have : X = ⋂ i : ℤ, ⋂ j : ℤ, {x : Z2 | x (i, j) + x (i + 1, j) + x (i, j + 1) = 0} := by
    ext x; simp [X]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact measurableSet_eq_fun (by fun_prop) measurable_const

lemma measurable_shiftH : Measurable shiftH := by unfold shiftH; fun_prop
lemma measurable_shiftV : Measurable shiftV := by unfold shiftV; fun_prop

/-! ## Coordinates -/

lemma measurable_y (k : ℕ) (v : ℤ × ℤ) : Measurable (fun ω : Ω => y k ω v) :=
  (measurable_of_countable (fun g : G k =>
    torus (per k) ((v.1 : ZMod (per k)) + g.1) ((v.2 : ZMod (per k)) + g.2))).comp
    (measurable_pi_apply k)

/-- `y k ω` is a point of `X`. -/
lemma y_three_dot (k : ℕ) (ω : Ω) (i j : ℤ) :
    y k ω (i, j) + y k ω (i + 1, j) + y k ω (i, j + 1) = 0 :=
  torus_three_dot rfl (two_le_mE k) _ _ i j

lemma F_eq_sum (ω : Ω) (v : ℤ × ℤ) (N : ℕ) (h : ∀ k, N ≤ k → y k ω v = 0) :
    F ω v = ∑ k ∈ range N, y k ω v := by
  unfold F
  refine finsum_eq_sum_of_support_subset _ ?_
  intro k hk
  simp only [Function.mem_support, coe_range, Set.mem_Iio] at hk ⊢
  by_contra hc
  exact hk (h k (by omega))

lemma F_eq_zero (ω : Ω) (v : ℤ × ℤ) (h : ¬ ∃ N, ∀ k, y (N + k) ω v = 0) : F ω v = 0 := by
  unfold F
  refine finsum_of_infinite_support ?_
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  apply h
  refine ⟨N + 1, fun k => ?_⟩
  by_contra hc
  have := hN (show N + 1 + k ∈ Function.support (fun k => y k ω v) from hc)
  omega

lemma measurable_F_apply (v : ℤ × ℤ) : Measurable (fun ω => F ω v) := by
  refine measurable_to_countable' fun c => ?_
  have hset : (fun ω => F ω v) ⁻¹' {c} =
      {ω | (∃ N, (∀ k, y (N + k) ω v = 0) ∧ ∑ k ∈ range N, y k ω v = c) ∨
        ((¬ ∃ N, ∀ k, y (N + k) ω v = 0) ∧ (0 : ZMod 2) = c)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    by_cases h : ∃ N, ∀ k, y (N + k) ω v = 0
    · obtain ⟨N, hN⟩ := h
      have hF : F ω v = ∑ k ∈ range N, y k ω v := F_eq_sum ω v N (fun k hk => by
        have := hN (k - N); rwa [Nat.add_sub_cancel' hk] at this)
      constructor
      · intro hc; exact Or.inl ⟨N, hN, hF ▸ hc⟩
      · rintro (⟨N', hN', hs⟩ | ⟨hn, _⟩)
        · rw [F_eq_sum ω v N' (fun k hk => by
            have := hN' (k - N'); rwa [Nat.add_sub_cancel' hk] at this)]; exact hs
        · exact absurd ⟨N, hN⟩ hn
    · rw [F_eq_zero ω v h]
      constructor
      · intro hc; exact Or.inr ⟨h, hc⟩
      · rintro (⟨N', hN', _⟩ | ⟨_, hc⟩)
        · exact absurd ⟨N', hN'⟩ h
        · exact hc
  rw [hset]
  have hy : ∀ k, Measurable (fun ω => y k ω v = 0) := fun k =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_y k v) measurable_const)
  have hs : ∀ N, Measurable (fun ω => ∑ k ∈ range N, y k ω v = c) := fun N =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun
      (Finset.measurable_sum _ fun k _ => measurable_y k v) measurable_const)
  refine measurableSet_setOfPred.2 (Measurable.or ?_ ?_)
  · exact Measurable.exists fun N => (Measurable.forall fun k => hy (N + k)).and (hs N)
  · exact (Measurable.exists fun N => Measurable.forall fun k => hy (N + k)).not.and measurable_const

lemma measurable_F : Measurable F := measurable_pi_iff.2 measurable_F_apply

instance : IsProbabilityMeasure P := by unfold P; infer_instance

instance : IsProbabilityMeasure nu := by unfold nu; infer_instance

/-! ## Density bound -/

/-- `3^m · 2^{k+5} ≤ (2^m - 1)²` when `m ≥ 3k + 21`. -/
lemma numeric_bound (k m : ℕ) (hm : 3 * k + 21 ≤ m) : 3 ^ m * 2 ^ (k + 5) ≤ (2 ^ m - 1) ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 3 * (k + 7) + r := ⟨m - 3 * (k + 7), by omega⟩
  have h1 : 3 ^ (3 * (k + 7) + r) * 2 ^ (k + 7) ≤ 4 ^ (3 * (k + 7) + r) := by
    calc 3 ^ (3 * (k + 7) + r) * 2 ^ (k + 7) = (3 ^ 3 * 2) ^ (k + 7) * 3 ^ r := by
          rw [pow_add, pow_mul, mul_pow]; ring
      _ ≤ (4 ^ 3) ^ (k + 7) * 4 ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
      _ = 4 ^ (3 * (k + 7) + r) := by rw [← pow_mul, ← pow_add]
  set M := 3 * (k + 7) + r
  have h2 : 4 ^ M ≤ 4 * (2 ^ M - 1) ^ 2 := by
    have hA : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 4 ^ M = (2 ^ M) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    obtain ⟨B, hB⟩ : ∃ B, 2 ^ M = B + 1 := ⟨2 ^ M - 1, by omega⟩
    rw [hB, Nat.add_sub_cancel]
    have : 1 ≤ B := by omega
    nlinarith
  have h3 : 3 ^ M * 2 ^ (k + 7) = 4 * (3 ^ M * 2 ^ (k + 5)) := by ring
  omega

/-- The density bound `δ_k = 2^{-(k+5)}`. -/
noncomputable def dens (k : ℕ) : ENNReal := (2⁻¹ : ENNReal) ^ (k + 5)

lemma unif_apply (k : ℕ) (s : Set (G k)) :
    unif k s = ((Fintype.card (G k) : ENNReal))⁻¹ * Measure.count s := by
  rw [unif, smul_apply, smul_eq_mul]

lemma P_coord (k : ℕ) (s : Set (G k)) : P {ω | ω k ∈ s} = unif k s :=
  (measurePreserving_eval_infinitePi unif k).measure_preimage
    (MeasurableSet.of_discrete).nullMeasurableSet

lemma P_y_ne_zero (k : ℕ) (v : ℤ × ℤ) : P {ω | y k ω v ≠ 0} ≤ dens k := by
  set S : Set (G k) := {g | torus (per k) ((v.1 : ZMod (per k)) + g.1)
    ((v.2 : ZMod (per k)) + g.2) ≠ 0}
  have h1 : P {ω | y k ω v ≠ 0} = unif k S := P_coord k S
  rw [h1, unif_apply]
  set T : Finset (G k) := univ.filter (fun g : G k => torus (per k) g.1 g.2 ≠ 0)
  have hS : S = ((T.map (Equiv.subRight (((v.1 : ZMod (per k)), (v.2 : ZMod (per k))))).toEmbedding
      : Finset (G k)) : Set (G k)) := by
    ext g
    simp only [S, T, Set.mem_ofPred_eq, coe_map, Equiv.coe_toEmbedding, Set.mem_image,
      mem_coe, Finset.mem_filter, mem_univ, true_and, Equiv.subRight_apply]
    constructor
    · intro hg
      exact ⟨(v.1 + g.1, v.2 + g.2), hg, by ext <;> simp⟩
    · rintro ⟨h, hh, rfl⟩
      simpa using hh
  rw [hS, Measure.count_apply_finset, card_map]
  have hc : T.card ≤ 3 ^ mE k := card_torus_ne_zero rfl
  have hG : Fintype.card (G k) = per k ^ 2 := by simp [G, sq]
  have hnum := numeric_bound k (mE k) (mE_ge k)
  rw [hG]
  unfold dens
  rw [← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le]
  calc ((per k ^ 2 : ℕ) : ENNReal)⁻¹ * (T.card : ENNReal) * 2 ^ (k + 5)
      = ((per k ^ 2 : ℕ) : ENNReal)⁻¹ * ((T.card * 2 ^ (k + 5) : ℕ) : ENNReal) := by
        push_cast; ring
    _ ≤ ((per k ^ 2 : ℕ) : ENNReal)⁻¹ * ((per k ^ 2 : ℕ) : ENNReal) := by
        gcongr
        exact le_trans (Nat.mul_le_mul_right _ hc) hnum
    _ = 1 := ENNReal.inv_mul_cancel (by have := per_ge k; positivity) (ENNReal.natCast_ne_top _)

lemma tsum_dens_shift (N : ℕ) : ∑' k, dens (N + k) = (2⁻¹ : ENNReal) ^ (N + 4) := by
  unfold dens
  have : ∀ k, (2⁻¹ : ENNReal) ^ (N + k + 5) = (2⁻¹) ^ (N + 5) * (2⁻¹) ^ k := fun k => by
    rw [← pow_add]; ring_nf
  simp_rw [this]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    pow_succ (2⁻¹ : ENNReal) (N + 4), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    mul_one]

lemma tsum_dens : ∑' k, dens k = (2⁻¹ : ENNReal) ^ 4 := by
  simpa using tsum_dens_shift 0

/-! ## Borel–Cantelli: the sum is a.s. locally finite, and lies in `X` -/

lemma ae_locFin : ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∃ N, ∀ k, N ≤ k → y k ω v = 0 := by
  rw [ae_all_iff]
  intro v
  have hs : (∑' k, P {ω | y k ω v ≠ 0}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k => P_y_ne_zero k v)
    rw [tsum_dens]; simp
  filter_upwards [ae_eventually_notMem hs] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  exact ⟨N, fun k hk => by simpa using hN k hk⟩

lemma F_mem_X (ω : Ω) (h : ∀ v : ℤ × ℤ, ∃ N, ∀ k, N ≤ k → y k ω v = 0) : F ω ∈ X := by
  intro i j
  obtain ⟨N1, h1⟩ := h (i, j)
  obtain ⟨N2, h2⟩ := h (i + 1, j)
  obtain ⟨N3, h3⟩ := h (i, j + 1)
  set N := N1 + N2 + N3
  rw [F_eq_sum ω _ N (fun k hk => h1 k (by omega)), F_eq_sum ω _ N (fun k hk => h2 k (by omega)),
    F_eq_sum ω _ N (fun k hk => h3 k (by omega)), ← sum_add_distrib, ← sum_add_distrib]
  exact sum_eq_zero fun k _ => y_three_dot k ω i j

lemma nu_X : nu X = 1 := by
  rw [nu, Measure.map_apply measurable_F measurableSet_X]
  have hae : ∀ᵐ ω ∂P, F ω ∈ X := by
    filter_upwards [ae_locFin] with ω hω using F_mem_X ω hω
  exact (prob_compl_eq_zero_iff (measurable_F measurableSet_X)).1 (ae_iff.1 hae)

/-! ## Translations and invariance -/

/-- Diagonal translation of `Ω` by `(a, b)`. -/
noncomputable def T (a b : ℕ) (ω : Ω) : Ω := fun k => ω k + ((a : ZMod (per k)), (b : ZMod (per k)))

lemma y_T (a b k : ℕ) (ω : Ω) (v : ℤ × ℤ) : y k (T a b ω) v = y k ω (v.1 + a, v.2 + b) := by
  simp only [y, T, Prod.fst_add, Prod.snd_add]
  push_cast
  ring_nf

lemma F_T (a b : ℕ) (ω : Ω) : F (T a b ω) = fun v => F ω (v.1 + a, v.2 + b) := by
  funext v; simp only [F, y_T]

lemma measurable_T (a b : ℕ) : Measurable (T a b) :=
  measurable_pi_iff.2 fun k => (measurable_of_countable (fun g : G k =>
    g + ((a : ZMod (per k)), (b : ZMod (per k))))).comp (measurable_pi_apply k)

lemma unif_map_add (k : ℕ) (d : G k) : (unif k).map (· + d) = unif k := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, unif_apply, unif_apply]
  congr 1
  have : (· + d) ⁻¹' s = (· + -d) '' s := by
    ext g; constructor
    · intro h; exact ⟨g + d, h, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [this, Measure.count_injective_image (add_left_injective _)]

lemma T_measurePreserving (a b : ℕ) : MeasurePreserving (T a b) P P := by
  refine ⟨measurable_T a b, ?_⟩
  have := Measure.infinitePi_map_pi (μ := unif)
    (f := fun k (g : G k) => g + ((a : ZMod (per k)), (b : ZMod (per k))))
    (fun k => measurable_of_countable _)
  unfold P
  rw [show T a b = fun x k => x k + ((a : ZMod (per k)), (b : ZMod (per k))) from rfl, this]
  congr 1
  funext k
  exact unif_map_add k _

lemma nu_shiftH : nu.map shiftH = nu := by
  rw [nu, Measure.map_map measurable_shiftH measurable_F]
  have : shiftH ∘ F = F ∘ T 1 0 := by
    funext ω; rw [Function.comp_apply, Function.comp_apply, F_T]; funext v; simp [shiftH]
  rw [this, ← Measure.map_map measurable_F (measurable_T 1 0), (T_measurePreserving 1 0).map_eq]

lemma nu_shiftV : nu.map shiftV = nu := by
  rw [nu, Measure.map_map measurable_shiftV measurable_F]
  have : shiftV ∘ F = F ∘ T 0 1 := by
    funext ω; rw [Function.comp_apply, Function.comp_apply, F_T]; funext v; simp [shiftV]
  rw [this, ← Measure.map_map measurable_F (measurable_T 0 1), (T_measurePreserving 0 1).map_eq]

end Boyle
