import Boyle.PosEnt

/-!
# Ergodicity of `μ`, and the main theorem

`μ A = M(B)` for `B = {(y, ω) : pc 0 0 y + F ω ∈ A}` and `M = haarX ⊗ P` (the four pieces give equal
mass).  For invariant `A`, `B` is invariant under the joint action of `shiftH × T 2 0`,
`shiftV × T 0 2` on `M`.  Then `M(B) ∈ {0, 1}`:
* (abstract lemma) pairwise independent sets `K_m` with `M(G ∩ K_m)` constant force `M(G ∩ K_m) = M(K)M(G)`;
* row windows far apart are independent under `haarX`;
* the `Ω`-side is handled by the Chinese remainder theorem as in `P_inter_cyl`.
-/

open MeasureTheory Finset Filter Topology

namespace Boyle

/-! ## An abstract second-moment lemma -/

lemma second_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g u : E) (k : ℕ → E) (p c gm : ℝ)
    (huu : inner ℝ u u = 1) (hku : ∀ i, inner ℝ (k i) u = p) (hkk : ∀ i, inner ℝ (k i) (k i) = p)
    (hkl : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = p ^ 2)
    (hgk : ∀ i, inner ℝ g (k i) = c) (hgu : inner ℝ g u = gm) (hgg : inner ℝ g g ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : c = p * gm := by
  set δ := c - p * gm
  set e : ℕ → E := fun i => k i - p • u
  have hee : ∀ i j, inner ℝ (e i) (e j) = if i = j then p - p ^ 2 else 0 := by
    intro i j
    have hu' : ∀ i, inner ℝ u (k i) = p := fun i => by rw [real_inner_comm]; exact hku i
    simp only [e, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hku, hu',
      huu, RCLike.conj_to_real]
    split_ifs with h
    · subst h; rw [hkk]; ring
    · rw [hkl i j h]; ring
  have hge : ∀ i, inner ℝ g (e i) = δ := by
    intro i
    simp only [e, δ, inner_sub_right, inner_smul_right, hgk, hgu]
  have key : ∀ (N : ℕ) (t : ℝ), 0 ≤ t ^ 2 * inner ℝ g g - 2 * t * (N * δ) + N * (p - p ^ 2) := by
    intro N t
    have h0 := real_inner_self_nonneg (x := t • g - ∑ i ∈ range N, e i)
    have hs1 : inner ℝ (∑ i ∈ range N, e i) (∑ i ∈ range N, e i) = N * (p - p ^ 2) := by
      rw [sum_inner]
      simp_rw [inner_sum, hee]
      simp only [Finset.sum_ite_eq, Finset.mem_range]
      rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_range.1 hx))]
      simp; ring
    have hs2 : inner ℝ g (∑ i ∈ range N, e i) = N * δ := by
      rw [inner_sum]; simp [hge]
    have hs3 : inner ℝ (∑ i ∈ range N, e i) g = N * δ := by
      rw [real_inner_comm]; exact hs2
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hs1, hs2, hs3,
      RCLike.conj_to_real] at h0
    nlinarith [h0]
  by_contra hne
  have hδ : δ ≠ 0 := fun h => hne (by simp only [δ] at h; linarith)
  have hδ2 : 0 < δ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ ^ 2)
  have h := key N (N * δ)
  have hgg0 : 0 ≤ inner ℝ g g := real_inner_self_nonneg
  have hpp : p - p ^ 2 ≤ 1 := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N * δ) ^ 2 * inner ℝ g g ≤ (N * δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgg (sq_nonneg ((N : ℝ) * δ))
    linarith
  have h2 : (N : ℝ) * (p - p ^ 2) ≤ N := by nlinarith
  have h3 : (N : ℝ) * δ ^ 2 ≤ 1 := by
    have : (N : ℝ) ^ 2 * δ ^ 2 ≤ N := by nlinarith
    by_cases hN' : (N : ℝ) = 0
    · rw [hN']; simp
    · have hNp : 0 < (N : ℝ) := lt_of_le_of_ne hN0 (Ne.symm hN')
      nlinarith
  rw [div_lt_iff₀ hδ2] at hN
  linarith

/-- Measure version: if `m(K_i) = p`, `m(K_i ∩ K_j) = p²` (`i ≠ j`) and `m(G ∩ K_i) = c` for all
`i`, then `c = p · m(G)`. -/
lemma indep_avg {α : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (K : ℕ → Set α) (G : Set α) (hK : ∀ i, MeasurableSet (K i)) (hG : MeasurableSet G) (p c : ℝ)
    (hp : ∀ i, m.real (K i) = p) (hpp : ∀ i j, i ≠ j → m.real (K i ∩ K j) = p ^ 2)
    (hc : ∀ i, m.real (G ∩ K i) = c) : c = p * m.real G := by
  let ind : ∀ s : Set α, MeasurableSet s → Lp ℝ 2 m := fun s hs =>
    indicatorConstLp 2 hs (measure_ne_top m s) (1 : ℝ)
  have hin : ∀ s t (hs : MeasurableSet s) (ht : MeasurableSet t),
      inner ℝ (ind s hs) (ind t ht) = m.real (s ∩ t) := fun s t hs ht =>
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hs ht
  have hp0 : 0 ≤ p := by rw [← hp 0]; exact measureReal_nonneg
  have hp1 : p ≤ 1 := by rw [← hp 0]; exact measureReal_le_one
  refine second_moment (ind G hG) (ind Set.univ MeasurableSet.univ) (fun i => ind (K i) (hK i))
    p c (m.real G) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp0 hp1
  · rw [hin]; simp
  · intro i; rw [hin, Set.inter_univ, hp]
  · intro i; rw [hin, Set.inter_self, hp]
  · intro i j h; rw [hin, hpp i j h]
  · intro i; rw [hin, hc]
  · rw [hin, Set.inter_univ]
  · rw [hin, Set.inter_self]; exact measureReal_le_one

/-! ## Uniform words and independence of far-apart row windows under `X`-invariant measures -/

/-- Any additive word map onto a finite group, surjective on `X`, has uniform law under an
`X`-translation-invariant probability measure. -/
lemma word_unif (m : Measure Z2) [IsProbabilityMeasure m] (hm : ∀ g ∈ X, m.map (· + g) = m)
    {H : Type*} [AddCommGroup H] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (π : Z2 → H) (hπ : Measurable π) (hadd : ∀ x y, π (x + y) = π x + π y)
    (hsurj : ∀ w, ∃ g ∈ X, π g = w) (w : H) : m (π ⁻¹' {w}) = (Fintype.card H : ENNReal)⁻¹ := by
  have hmeas : ∀ w : H, MeasurableSet (π ⁻¹' {w}) := fun w => hπ (measurableSet_singleton w)
  have heq : ∀ w', m (π ⁻¹' {w'}) = m (π ⁻¹' {w}) := by
    intro w'
    obtain ⟨g, hg, hgw⟩ := hsurj (w' - w)
    conv_lhs => rw [← hm g hg]
    rw [Measure.map_apply (by fun_prop) (hmeas w')]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hadd, hgw]
    constructor
    · intro h; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
    · intro h; rw [h]; abel
  have hsum : ∑ w' : H, m (π ⁻¹' {w'}) = 1 := by
    rw [sum_measure_preimage_singleton _ (fun w' _ => hmeas w')]
    simp
  simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)

lemma word_unif_set (m : Measure Z2) [IsProbabilityMeasure m] (hm : ∀ g ∈ X, m.map (· + g) = m)
    {H : Type*} [AddCommGroup H] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (π : Z2 → H) (hπ : Measurable π) (hadd : ∀ x y, π (x + y) = π x + π y)
    (hsurj : ∀ w, ∃ g ∈ X, π g = w) (S : Finset H) :
    m (π ⁻¹' S) = S.card * (Fintype.card H : ENNReal)⁻¹ := by
  rw [← sum_measure_preimage_singleton _ (fun w _ => hπ (measurableSet_singleton w))]
  simp [word_unif m hm π hπ hadd hsurj]

/-- Two row windows on the same row, the second starting at least `L` after the first, carry
independent words. -/
lemma exists_X_two (a b : ℤ) (L n : ℕ) (hn : L ≤ n) (w₁ w₂ : Fin L → ZMod 2) :
    ∃ g ∈ X, rowW a b L g = w₁ ∧ rowW (a + n) b L g = w₂ := by
  set w : Fin (n + L) → ZMod 2 := fun t =>
    if h : (t : ℕ) < L then w₁ ⟨t, h⟩ else if h' : n ≤ (t : ℕ) then w₂ ⟨t - n, by omega⟩ else 0
  obtain ⟨g, hg, hgw⟩ := exists_X_rowW a b (n + L) w
  refine ⟨g, hg, funext fun t => ?_, funext fun t => ?_⟩
  · have := congrFun hgw ⟨t, by omega⟩
    simp only [rowW, w, dif_pos t.2] at this ⊢
    exact this
  · have := congrFun hgw ⟨n + t, by omega⟩
    have h1 : ¬ (n + (t : ℕ) < L) := by omega
    simp only [rowW, w, dif_neg h1, dif_pos (Nat.le_add_right n t)] at this ⊢
    push_cast at this
    rw [show a + ((n : ℤ) + (t : ℤ)) = a + n + t by ring] at this
    rw [this]; congr 1; ext; simp

lemma rowW_indep (m : Measure Z2) [IsProbabilityMeasure m] (hm : ∀ g ∈ X, m.map (· + g) = m)
    (a b : ℤ) (L n : ℕ) (hn : L ≤ n) (S₁ S₂ : Finset (Fin L → ZMod 2)) :
    m (rowW a b L ⁻¹' S₁ ∩ rowW (a + n) b L ⁻¹' S₂) =
      m (rowW a b L ⁻¹' S₁) * m (rowW (a + n) b L ⁻¹' S₂) := by
  have hR : ∀ a, Measurable (rowW a b L) := fun a => measurable_rowW a b L
  have hsurj : ∀ a w, ∃ g ∈ X, rowW a b L g = w := fun a w => exists_X_rowW a b L w
  set π : Z2 → (Fin L → ZMod 2) × (Fin L → ZMod 2) := fun x => (rowW a b L x, rowW (a + n) b L x)
  have hπ : Measurable π := (hR a).prodMk (hR (a + n))
  have hpre : rowW a b L ⁻¹' S₁ ∩ rowW (a + n) b L ⁻¹' S₂ = π ⁻¹' ↑(S₁ ×ˢ S₂) := by
    ext x; simp [π]
  rw [hpre, word_unif_set m hm π hπ (fun _ _ => rfl)
      (fun w => exists_X_two a b L n hn w.1 w.2 |>.imp fun g h => ⟨h.1, Prod.ext h.2.1 h.2.2⟩),
    word_unif_set m hm _ (hR a) (fun _ _ => rfl) (hsurj a),
    word_unif_set m hm _ (hR (a + n)) (fun _ _ => rfl) (hsurj (a + n))]
  rw [Finset.card_product, Fintype.card_prod]
  push_cast
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]
  ring

/-! ## The joint action on `haarX ⊗ P` -/

/-- The product measure. -/
noncomputable def M : Measure (Z2 × Ω) := haarX.prod P

instance : IsProbabilityMeasure M := by unfold M; infer_instance

lemma T_comp (a b c d : ℕ) (ω : Ω) : T a b (T c d ω) = T (a + c) (b + d) ω := by
  funext k; simp only [T]; push_cast; ext <;> simp <;> ring

/-- The joint map `(σ_{(a,b)}, T (2a) (2b))`. -/
noncomputable def J (a b : ℕ) : Z2 × Ω → Z2 × Ω :=
  Prod.map (shiftH^[a] ∘ shiftV^[b]) (T (2 * a) (2 * b))

lemma mp_shiftH : MeasurePreserving shiftH haarX haarX := ⟨measurable_shiftH, haarX_shiftH⟩
lemma mp_shiftV : MeasurePreserving shiftV haarX haarX := ⟨measurable_shiftV, haarX_shiftV⟩

lemma J_mp (a b : ℕ) : MeasurePreserving (J a b) M M :=
  ((mp_shiftH.iterate a).comp (mp_shiftV.iterate b)).prod (T_measurePreserving _ _)

lemma J_measurable (a b : ℕ) : Measurable (J a b) := (J_mp a b).measurable

lemma J_succ_left (a b : ℕ) : J (a + 1) b = Prod.map shiftH (T 2 0) ∘ J a b := by
  funext p
  simp only [J, Function.comp, Prod.map, Function.iterate_succ_apply', T_comp]
  congr 2 <;> ring

lemma J_succ_right (b : ℕ) : J 0 (b + 1) = Prod.map shiftV (T 0 2) ∘ J 0 b := by
  funext p
  simp only [J, Function.comp, Prod.map, Function.iterate_succ_apply', T_comp,
    Function.iterate_zero, id]
  congr 2 <;> ring

lemma J_inv (C : Set (Z2 × Ω)) (hH : Prod.map shiftH (T 2 0) ⁻¹' C = C)
    (hV : Prod.map shiftV (T 0 2) ⁻¹' C = C) (a b : ℕ) : J a b ⁻¹' C = C := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      ext ⟨y, ω⟩
      have : T 0 0 ω = ω := by funext k; simp [T]
      simp [J, this]
    | succ b ih => rw [J_succ_right, Set.preimage_comp, hV, ih]
  | succ a ih => rw [J_succ_left, Set.preimage_comp, hH, ih]

/-! ## The `Ω` side: invariant finite measures are proportional to `P` on cylinders -/

lemma per_odd (k : ℕ) : per k % 2 = 1 := by
  have h2 := two_le_mE k
  have : 2 ^ mE k = 2 * 2 ^ (mE k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 1 ≤ 2 ^ (mE k - 1) := Nat.one_le_two_pow
  unfold per; omega

lemma exists_T2 (s : Finset ℕ) (d : ∀ i : s, G i) :
    ∃ a b : ℕ, ∀ i : s, ((((2 * a : ℕ) : ZMod (per i)), ((2 * b : ℕ) : ZMod (per i))) : G i) = d i := by
  obtain ⟨a, b, hab⟩ := exists_T s (fun i => (((per i + 1) / 2 : ℕ) : ZMod (per i)) • d i)
  refine ⟨a, b, fun i => ?_⟩
  have h2 : ((2 * ((per i + 1) / 2) : ℕ) : ZMod (per i)) = 1 := by
    have := per_odd i
    rw [show 2 * ((per i + 1) / 2) = per i + 1 by omega]
    push_cast; simp
  have := hab i
  rw [Prod.ext_iff] at this
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
  refine Prod.ext ?_ ?_
  · simp only; push_cast; rw [this.1, ← mul_assoc]
    rw [show (2 : ZMod (per i)) * (((per i + 1) / 2 : ℕ) : ZMod (per i)) =
      ((2 * ((per i + 1) / 2) : ℕ) : ZMod (per i)) by push_cast; ring, h2, one_mul]
  · simp only; push_cast; rw [this.2, ← mul_assoc]
    rw [show (2 : ZMod (per i)) * (((per i + 1) / 2 : ℕ) : ZMod (per i)) =
      ((2 * ((per i + 1) / 2) : ℕ) : ZMod (per i)) by push_cast; ring, h2, one_mul]

lemma cyl_formula (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hρ : ∀ a b : ℕ, ρ.map (T (2 * a) (2 * b)) = ρ) (s : Finset ℕ) (E : Set (∀ i : s, G i)) :
    ρ (s.restrict ⁻¹' E) = Measure.count E * (ρ.map s.restrict) {0} := by
  have hr : Measurable (s.restrict : Ω → ∀ i : s, G i) := Finset.measurable_restrict _
  have hinv : ∀ d, (ρ.map s.restrict).map (· + d) = ρ.map s.restrict := by
    intro d
    obtain ⟨a, b, hab⟩ := exists_T2 s d
    have hcomm : (· + d) ∘ (s.restrict : Ω → ∀ i : s, G i) = s.restrict ∘ T (2 * a) (2 * b) := by
      funext ω; funext i; simp [T, ← hab i]
    rw [Measure.map_map (measurable_of_countable _) hr, hcomm,
      ← Measure.map_map hr (measurable_T _ _), hρ]
  rw [← measure_of_transl_inv _ hinv E, Measure.map_apply hr (MeasurableSet.of_discrete)]

lemma rho_cyl (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hρ : ∀ a b : ℕ, ρ.map (T (2 * a) (2 * b)) = ρ) (s : Finset ℕ) (E : Set (∀ i : s, G i)) :
    ρ (s.restrict ⁻¹' E) = ρ Set.univ * P (s.restrict ⁻¹' E) := by
  have hP : ∀ a b : ℕ, P.map (T (2 * a) (2 * b)) = P := fun a b => (T_measurePreserving _ _).map_eq
  have h1 := cyl_formula ρ hρ s E
  have h2 := cyl_formula ρ hρ s Set.univ
  have h3 := cyl_formula P hP s E
  have h4 := cyl_formula P hP s Set.univ
  simp only [Set.preimage_univ, measure_univ] at h2 h4
  set N : ENNReal := Measure.count (Set.univ : Set (∀ i : s, G i))
  have hN0 : N ≠ 0 := Measure.count_ne_zero_iff.2 Set.univ_nonempty
  have hNt : N ≠ ⊤ := by
    simp only [N, ne_eq, Measure.count_apply_eq_top, Set.not_infinite]; exact Set.toFinite _
  set x := (ρ.map s.restrict) {0}
  set z := (P.map s.restrict) {0}
  have hx : x = ρ Set.univ / N := by rw [h2, mul_comm, ENNReal.mul_div_cancel_right hN0 hNt]
  have hz : z = 1 / N := by rw [h4, mul_comm, ENNReal.mul_div_cancel_right hN0 hNt]
  rw [h1, h3, hx, hz]
  simp only [div_eq_mul_inv, one_mul]
  ring

/-! ## The `Z2` side: row cylinders factor out of an invariant set -/

lemma rowW_shift (a b : ℤ) (L n : ℕ) (x : Z2) :
    rowW a b L (shiftH^[n] x) = rowW (a + n) b L x := by
  funext t; simp only [rowW, iterate_shiftH_apply]; congr 1; ext <;> simp; ring

lemma restrict_T_fix (s : Finset ℕ) (n : ℕ) (hn : (∏ i ∈ s, per i) ∣ n) (ω : Ω) :
    (s.restrict (T (2 * n) (2 * 0) ω) : ∀ i : s, G i) = s.restrict ω := by
  funext i
  have hd : per i ∣ 2 * n := (Finset.dvd_prod_of_mem per i.2).trans (hn.trans (dvd_mul_left n 2))
  have h0 : ((2 * n : ℕ) : ZMod (per i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Finset.restrict, T, h0, mul_zero, Nat.cast_zero]
  simp

lemma haarX_rowW_set (a b : ℤ) (L : ℕ) (S : Finset (Fin L → ZMod 2)) :
    haarX (rowW a b L ⁻¹' S) = S.card * (Fintype.card (Fin L → ZMod 2) : ENNReal)⁻¹ :=
  word_unif_set haarX haarX_transl _ (measurable_rowW a b L) (fun _ _ => rfl) (exists_X_rowW a b L) S

lemma step5 (C : Set (Z2 × Ω)) (hC : MeasurableSet C) (hJ : ∀ a b, J a b ⁻¹' C = C)
    (s : Finset ℕ) (E : Set (∀ i : s, G i)) (a b : ℤ) (L : ℕ) (S : Finset (Fin L → ZMod 2)) :
    M (C ∩ ((rowW a b L ⁻¹' S) ×ˢ (s.restrict ⁻¹' E))) =
      haarX (rowW a b L ⁻¹' S) * M (C ∩ (Set.univ ×ˢ (s.restrict ⁻¹' E))) := by
  set D : Set Ω := s.restrict ⁻¹' E
  have hD : MeasurableSet D := (Finset.measurable_restrict _) (MeasurableSet.of_discrete)
  have hR : ∀ c, MeasurableSet (rowW c b L ⁻¹' S) := fun c =>
    measurable_rowW c b L (Finset.measurableSet _)
  set q := ∏ i ∈ s, per i
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => NeZero.ne _)
  set nn : ℕ → ℕ := fun m => q * (L + 1) * m
  have hK : ∀ m, J (nn m) 0 ⁻¹' (C ∩ ((rowW a b L ⁻¹' S) ×ˢ D)) =
      C ∩ ((rowW (a + nn m) b L ⁻¹' S) ×ˢ D) := by
    intro m
    rw [Set.preimage_inter, hJ]
    congr 1
    ext ⟨y, ω⟩
    simp only [J, D, Set.mem_preimage, Set.mem_prod, Prod.map, Function.comp,
      Function.iterate_zero, id, rowW_shift]
    rw [restrict_T_fix s (nn m) (dvd_mul_of_dvd_left (dvd_mul_right q _) m)]
  have hc : ∀ m, M (C ∩ ((rowW (a + nn m) b L ⁻¹' S) ×ˢ D)) = M (C ∩ ((rowW a b L ⁻¹' S) ×ˢ D)) := by
    intro m
    rw [← hK m]
    exact (J_mp _ _).measure_preimage (hC.inter ((hR a).prod hD)).nullMeasurableSet
  have hpos : ∀ c, haarX (rowW c b L ⁻¹' S) = haarX (rowW a b L ⁻¹' S) := fun c => by
    rw [haarX_rowW_set, haarX_rowW_set]
  have hind : ∀ m l, m < l → haarX (rowW (a + nn m) b L ⁻¹' S ∩ rowW (a + nn l) b L ⁻¹' S) =
      haarX (rowW a b L ⁻¹' S) * haarX (rowW a b L ⁻¹' S) := by
    intro m l hml
    have hle : nn m ≤ nn l := Nat.mul_le_mul_left _ hml.le
    have hL : L ≤ nn l - nn m := by
      have e1 : nn l - nn m = q * (L + 1) * (l - m) := by simp only [nn]; rw [Nat.mul_sub]
      rw [e1]
      calc L ≤ 1 * (L + 1) * 1 := by omega
        _ ≤ q * (L + 1) * (l - m) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hq) (by omega)
    have e : a + (nn l : ℤ) = (a + nn m) + ((nn l - nn m : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; ring
    rw [e, rowW_indep haarX haarX_transl _ b L _ hL S S, hpos (a + nn m),
      hpos (a + nn m + (nn l - nn m : ℕ))]
  set p : ℝ := (haarX (rowW a b L ⁻¹' S)).toReal
  have hM : ∀ A : Set Z2, M (A ×ˢ Set.univ) = haarX A := fun A => by
    rw [M, Measure.prod_prod, measure_univ, mul_one]
  have key := indep_avg M (fun m => (rowW (a + nn m) b L ⁻¹' S) ×ˢ Set.univ)
    (C ∩ (Set.univ ×ˢ D)) (fun m => (hR _).prod MeasurableSet.univ)
    (hC.inter (MeasurableSet.univ.prod hD)) p (M.real (C ∩ ((rowW a b L ⁻¹' S) ×ˢ D)))
    (fun m => by simp only [Measure.real, hM, hpos, p])
    (fun m l hml => by
      simp only [Measure.real]
      rw [Set.prod_inter_prod, Set.inter_self, hM]
      rcases lt_or_gt_of_ne hml with h | h
      · rw [hind m l h, ENNReal.toReal_mul]; ring
      · rw [Set.inter_comm, hind l m h, ENNReal.toReal_mul]; ring)
    (fun m => by
      simp only [Measure.real]
      rw [← hc m]
      congr 2
      ext ⟨y, ω⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, and_true]
      tauto)
  simp only [Measure.real, p, ← ENNReal.toReal_mul] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 key

/-! ## Finite cylinders of `X` are row cylinders -/

lemma cyl_rowW (s₁ : Finset (ℤ × ℤ)) (t₁ : Set (∀ i : s₁, ZMod 2)) :
    ∃ (a b : ℤ) (L : ℕ) (S : Finset (Fin L → ZMod 2)),
      ∀ x ∈ X, (x ∈ cylinder s₁ t₁ ↔ rowW a b L x ∈ S) := by
  classical
  set R : ℕ := ∑ v ∈ s₁, (v.1.natAbs + v.2.natAbs)
  have hR : ∀ v ∈ s₁, v.1.natAbs + v.2.natAbs ≤ R := fun v hv =>
    single_le_sum (f := fun v : ℤ × ℤ => v.1.natAbs + v.2.natAbs) (fun _ _ => Nat.zero_le _) hv
  set a : ℤ := -(R : ℤ)
  set L : ℕ := 4 * R + 1
  have det : ∀ x x' : Z2, x ∈ X → x' ∈ X → rowW a a L x = rowW a a L x' →
      ∀ v ∈ s₁, x v = x' v := by
    intro x x' hx hx' hw v hv
    have h1 := hR v hv
    obtain ⟨i, j⟩ := v
    simp only at h1
    obtain ⟨k, hk'⟩ : ∃ k : ℕ, j = a + k := ⟨(j + R).toNat, by omega⟩
    rw [hk']
    refine row_det hx hx' a k i fun t ht => ?_
    obtain ⟨u, hu⟩ : ∃ u : ℕ, i + t = a + u := ⟨(i + t + R).toNat, by omega⟩
    rw [hu]
    have := congrFun hw ⟨u, by omega⟩
    simpa [rowW] using this
  refine ⟨a, a, L, Finset.univ.filter
    (fun w => ∃ x ∈ X, rowW a a L x = w ∧ s₁.restrict x ∈ t₁), fun x hx => ?_⟩
  simp only [mem_cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨x, hx, rfl, h⟩
  · rintro ⟨x', hx', hw, ht⟩
    have : s₁.restrict x = s₁.restrict x' := by
      funext v; exact (det x' x hx' hx hw v.1 v.2).symm
    rwa [this]

lemma ae_fst_X : ∀ᵐ p ∂M, p.1 ∈ X := by
  rw [ae_iff]
  have : {p : Z2 × Ω | ¬ p.1 ∈ X} = Xᶜ ×ˢ Set.univ := by ext p; simp
  rw [this, M, Measure.prod_prod, (prob_compl_eq_zero_iff measurableSet_X).2 haarX_X, zero_mul]

/-! ## Assembling: an invariant set has measure `0` or `1` -/

lemma stage1 (C : Set (Z2 × Ω)) (hC : MeasurableSet C) (hJ : ∀ a b, J a b ⁻¹' C = C)
    (s : Finset ℕ) (E : Set (∀ i : s, G i)) (K : Set Z2) (hK : MeasurableSet K) :
    M (C ∩ (K ×ˢ (s.restrict ⁻¹' E))) = haarX K * M (C ∩ (Set.univ ×ˢ (s.restrict ⁻¹' E))) := by
  set D : Set Ω := s.restrict ⁻¹' E
  have hD : MeasurableSet D := (Finset.measurable_restrict _) (MeasurableSet.of_discrete)
  set Gs := C ∩ (Set.univ ×ˢ D)
  have hGs : MeasurableSet Gs := hC.inter (MeasurableSet.univ.prod hD)
  have hfst : ∀ K, MeasurableSet K → ((M.restrict Gs).map Prod.fst) K = M (C ∩ (K ×ˢ D)) := by
    intro K hK
    rw [Measure.map_apply measurable_fst hK, Measure.restrict_apply (measurable_fst hK)]
    congr 1; ext ⟨y, ω⟩; simp [Gs]; tauto
  have heq : (M.restrict Gs).map Prod.fst = M Gs • haarX := by
    refine ext_of_generate_finite (measurableCylinders _) generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (fun K hK => ?_) ?_
    · obtain ⟨s₁, t₁, ht₁, rfl⟩ := (mem_measurableCylinders K).1 hK
      obtain ⟨a, b, L, S, hS⟩ := cyl_rowW s₁ t₁
      rw [hfst _ ht₁.cylinder, Measure.smul_apply, smul_eq_mul]
      have hK' : MeasurableSet (rowW a b L ⁻¹' S) := measurable_rowW a b L (Finset.measurableSet _)
      have e1 : M (C ∩ (cylinder s₁ t₁ ×ˢ D)) = M (C ∩ ((rowW a b L ⁻¹' S) ×ˢ D)) := by
        refine measure_congr ?_
        filter_upwards [ae_fst_X] with p hp
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage, Finset.mem_coe, hS p.1 hp]
      have e2 : haarX (cylinder s₁ t₁) = haarX (rowW a b L ⁻¹' S) := by
        refine measure_congr ?_
        have hae : ∀ᵐ x ∂haarX, x ∈ X := (ae_iff).2 ((prob_compl_eq_zero_iff measurableSet_X).2 haarX_X)
        filter_upwards [hae] with x hx
        simp only [Set.mem_preimage, Finset.mem_coe, hS x hx]
      rw [e1, e2, step5 C hC hJ s E a b L S, mul_comm]
    · rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
  rw [← hfst K hK, heq, Measure.smul_apply, smul_eq_mul, mul_comm]

lemma stage2 (C : Set (Z2 × Ω)) (hC : MeasurableSet C) (hJ : ∀ a b, J a b ⁻¹' C = C)
    (K : Set Z2) (hK : MeasurableSet K) (D : Set Ω) (hD : MeasurableSet D) :
    M (C ∩ (K ×ˢ D)) = M C * (haarX K * P D) := by
  set ρ : Measure Ω := (M.restrict C).map Prod.snd
  have hρ : ∀ a b : ℕ, ρ.map (T (2 * a) (2 * b)) = ρ := by
    intro a b
    have hmp : MeasurePreserving (J a b) (M.restrict C) (M.restrict C) := by
      have := (J_mp a b).restrict_preimage hC
      rwa [hJ a b] at this
    have hcomm : T (2 * a) (2 * b) ∘ Prod.snd = Prod.snd ∘ J a b := rfl
    rw [Measure.map_map (measurable_T _ _) measurable_snd, hcomm,
      ← Measure.map_map measurable_snd (J_measurable a b), hmp.map_eq]
  have hρD : ∀ D, MeasurableSet D → ρ D = M (C ∩ (Set.univ ×ˢ D)) := by
    intro D hD
    rw [Measure.map_apply measurable_snd hD, Measure.restrict_apply (measurable_snd hD)]
    congr 1; ext ⟨y, ω⟩; simp; tauto
  have hρU : ρ Set.univ = M C := by
    rw [hρD _ MeasurableSet.univ, Set.univ_prod_univ, Set.inter_univ]
  set Ks := C ∩ (K ×ˢ Set.univ)
  have hKs : MeasurableSet Ks := hC.inter (hK.prod MeasurableSet.univ)
  have hsnd : ∀ D, MeasurableSet D → ((M.restrict Ks).map Prod.snd) D = M (C ∩ (K ×ˢ D)) := by
    intro D hD
    rw [Measure.map_apply measurable_snd hD, Measure.restrict_apply (measurable_snd hD)]
    congr 1; ext ⟨y, ω⟩; simp [Ks]; tauto
  have heq : (M.restrict Ks).map Prod.snd = (M C * haarX K) • P := by
    refine ext_of_generate_finite (measurableCylinders _) generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (fun D hD => ?_) ?_
    · obtain ⟨s, E, hE, rfl⟩ := (mem_measurableCylinders D).1 hD
      have hcyl : cylinder s E = s.restrict ⁻¹' E := rfl
      have hm : MeasurableSet (s.restrict ⁻¹' E) := hcyl ▸ hE.cylinder
      rw [hcyl, hsnd _ hm, stage1 C hC hJ s E K hK, Measure.smul_apply, smul_eq_mul]
      have := rho_cyl ρ hρ s E
      rw [hρD _ hm, hρU] at this
      rw [this]; ring
    · have h1 := stage1 C hC hJ ∅ Set.univ K hK
      rw [Set.preimage_univ, Set.univ_prod_univ, Set.inter_univ] at h1
      rw [hsnd _ MeasurableSet.univ, h1, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      ring
  rw [← hsnd D hD, heq, Measure.smul_apply, smul_eq_mul, mul_assoc]

lemma M_trivial (C : Set (Z2 × Ω)) (hC : MeasurableSet C) (hJ : ∀ a b, J a b ⁻¹' C = C) :
    M C = 0 ∨ M C = 1 := by
  have heq : M.restrict C = M C • M := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod
      (fun R hR => ?_) ?_
    · obtain ⟨K, hK, D, hD, rfl⟩ := hR
      rw [Measure.restrict_apply (hK.prod hD), Set.inter_comm, stage2 C hC hJ K hK D hD,
        Measure.smul_apply, smul_eq_mul, M, Measure.prod_prod]
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
  have h := congrArg (fun μ : Measure (Z2 × Ω) => μ C) heq
  simp only [Measure.restrict_apply hC, Set.inter_self, Measure.smul_apply, smul_eq_mul] at h
  by_cases h0 : M C = 0
  · exact Or.inl h0
  · right
    have h1 : M C * 1 = M C * M C := by rw [mul_one]; exact h
    exact ((ENNReal.mul_right_inj h0 (measure_ne_top _ _)).1 h1).symm

/-! ## Transfer to `μ` -/

/-- `B c d A = {(y, ω) : pc c d y + F ω ∈ A}`. -/
def Bset (c d : ℤ) (A : Set Z2) : Set (Z2 × Ω) := {p | pc c d p.1 + F p.2 ∈ A}

lemma measurableSet_Bset (c d : ℤ) {A : Set Z2} (hA : MeasurableSet A) :
    MeasurableSet (Bset c d A) :=
  (((measurable_pc c d).comp measurable_fst).add (measurable_F.comp measurable_snd)) hA

instance (c d : ℤ) : IsProbabilityMeasure (hp c d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pc c d).aemeasurable).2 inferInstance

lemma mu_eq_Bset {A : Set Z2} (hA : MeasurableSet A) :
    mu A = 4⁻¹ * (M (Bset 0 0 A) + M (Bset 1 0 A) + M (Bset 0 1 A) + M (Bset 1 1 A)) := by
  have hpc : ∀ c d, (hp c d).prod nu = M.map (Prod.map (pc c d) F) := fun c d => by
    rw [hp, nu, M, Measure.map_prod_map _ _ (measurable_pc c d) measurable_F]
  have hS : MeasurableSet (addp ⁻¹' A) := measurable_addp hA
  have hB : ∀ c d, M.map (Prod.map (pc c d) F) (addp ⁻¹' A) = M (Bset c d A) := fun c d => by
    rw [Measure.map_apply ((measurable_pc c d).prodMap measurable_F) hS]; rfl
  rw [mu, Measure.map_apply measurable_addp hA, muE, Measure.prod_smul_left, Measure.add_prod,
    Measure.add_prod, Measure.add_prod, hpc, hpc, hpc, hpc, Measure.smul_apply, smul_eq_mul]
  simp only [Measure.add_apply, hB]

lemma F_T10 (ω : Ω) : F (T 1 0 ω) = shiftH (F ω) := by
  rw [F_T]; funext v; simp [shiftH]

lemma F_T01 (ω : Ω) : F (T 0 1 ω) = shiftV (F ω) := by
  rw [F_T]; funext v; simp [shiftV]

lemma F_T20 (ω : Ω) : F (T 2 0 ω) = shiftH (shiftH (F ω)) := by
  rw [F_T]; funext v; simp [shiftH]; ring_nf

lemma F_T02 (ω : Ω) : F (T 0 2 ω) = shiftV (shiftV (F ω)) := by
  rw [F_T]; funext v; simp [shiftV]; ring_nf

lemma mu_ergodic : IsErgodic mu := by
  intro A hA hH hV
  have hH' : ∀ x, shiftH x ∈ A ↔ x ∈ A := fun x => Set.ext_iff.1 hH x
  have hV' : ∀ x, shiftV x ∈ A ↔ x ∈ A := fun x => Set.ext_iff.1 hV x
  have mpH : MeasurePreserving (Prod.map id (T 1 0)) M M :=
    (MeasurePreserving.id haarX).prod (T_measurePreserving 1 0)
  have mpV : MeasurePreserving (Prod.map id (T 0 1)) M M :=
    (MeasurePreserving.id haarX).prod (T_measurePreserving 0 1)
  have eH : ∀ d, Prod.map id (T 1 0) ⁻¹' Bset 1 d A = Bset 0 d A := fun d => by
    ext ⟨y, ω⟩
    simp only [Bset, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, id, F_T10]
    rw [← congrFun (shiftH_pc0 d) y]
    exact hH' (pc 0 d y + F ω)
  have eV : ∀ c, Prod.map id (T 0 1) ⁻¹' Bset c 1 A = Bset c 0 A := fun c => by
    ext ⟨y, ω⟩
    simp only [Bset, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, id, F_T01]
    rw [← congrFun (shiftV_pc0 c) y]
    exact hV' (pc c 0 y + F ω)
  have m1 : ∀ d, M (Bset 1 d A) = M (Bset 0 d A) := fun d => by
    rw [← eH d, mpH.measure_preimage (measurableSet_Bset 1 d hA).nullMeasurableSet]
  have m2 : ∀ c, M (Bset c 1 A) = M (Bset c 0 A) := fun c => by
    rw [← eV c, mpV.measure_preimage (measurableSet_Bset c 1 hA).nullMeasurableSet]
  have inv : ∀ a b, J a b ⁻¹' Bset 0 0 A = Bset 0 0 A := by
    refine J_inv _ ?_ ?_
    · ext ⟨y, ω⟩
      simp only [Bset, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, F_T20]
      have e : pc 0 0 (shiftH y) = shiftH (shiftH (pc 0 0 y)) := by
        have h1 := congrFun (shiftH_pc1 0) y
        have h2 := congrFun (shiftH_pc0 0) y
        simp only [Function.comp] at h1 h2
        rw [← h1, ← h2]
      rw [e]
      exact (hH' (shiftH (pc 0 0 y + F ω))).trans (hH' (pc 0 0 y + F ω))
    · ext ⟨y, ω⟩
      simp only [Bset, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, F_T02]
      have e : pc 0 0 (shiftV y) = shiftV (shiftV (pc 0 0 y)) := by
        have h1 := congrFun (shiftV_pc1 0) y
        have h2 := congrFun (shiftV_pc0 0) y
        simp only [Function.comp] at h1 h2
        rw [← h1, ← h2]
      rw [e]
      exact (hV' (shiftV (pc 0 0 y + F ω))).trans (hV' (pc 0 0 y + F ω))
  have hmu : mu A = M (Bset 0 0 A) := by
    rw [mu_eq_Bset hA, m1 0, m1 1, m2 0]
    set x := M (Bset 0 0 A)
    rw [show x + x + x + x = 4 * x by ring, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [hmu]
  exact M_trivial _ (measurableSet_Bset 0 0 hA) inv

/-- **Positive-entropy strengthening of the negative answer to Boyle's Question 14.2.** -/
theorem boylePosEntClaim : BoylePosEntClaim :=
  ⟨mu, inferInstance, mu_X, ⟨mu_shiftH, mu_shiftV⟩, mu_ergodic, mu_fullSupport, mu_not_haar,
    mu_entropy_H, mu_entropy_V⟩

end Boyle
