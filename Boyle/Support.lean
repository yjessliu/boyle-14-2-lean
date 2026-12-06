import Boyle.Ergodic

/-!
# Full support

* On `X`, a box pattern is determined by one row word (`row_det`), so it suffices that every row word
  `w` on `[a, a+L) × {b}` has positive `ν`-mass.
* Choose `ω` on the first `2L` coordinates: coordinates `< L` are `0` (contributing a word `w₀`), and
  coordinate `L + j` is a translate of torus `L + j` whose window is `e_j` or `0`, to correct `w₀` to `w`
  (`torus_unit`, `torus_zero_window`).  This head event has mass `∏ 1/|G k| > 0`.
* The tail `k ≥ 2L` is zero on the window except on an event of mass `≤ P(head) · L · 2^{-(2L+4)}`
  (independence of disjoint coordinates for boxes + density bound).
-/

open MeasureTheory Finset

namespace Boyle

lemma X_step {x : Z2} (hx : x ∈ X) (i j : ℤ) : x (i, j + 1) = x (i, j) + x (i + 1, j) := by
  have h := hx i j
  revert h
  generalize x (i, j) = A
  generalize x (i + 1, j) = B
  generalize x (i, j + 1) = C
  revert A B C
  decide

/-- On `X`, the value at `(i, b+k)` is determined by row `b` on `[i, i+k]`. -/
lemma row_det {x x₀ : Z2} (hx : x ∈ X) (hx₀ : x₀ ∈ X) (b : ℤ) :
    ∀ (k : ℕ) (i : ℤ), (∀ t : ℕ, t ≤ k → x (i + t, b) = x₀ (i + t, b)) →
      x (i, b + k) = x₀ (i, b + k) := by
  intro k
  induction k with
  | zero => intro i h; simpa using h 0 le_rfl
  | succ k ih =>
    intro i h
    have e : b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 := by push_cast; ring
    rw [e, X_step hx, X_step hx₀, ih i (fun t ht => h t (by omega)),
      ih (i + 1) (fun t ht => by
        have := h (t + 1) (by omega); push_cast at this ⊢; rwa [add_assoc, add_comm 1 (t : ℤ)])]

lemma nu_compl_X : nu Xᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_X).2 nu_X

lemma measurableSet_rowWord (a b : ℤ) (L : ℕ) (w : ℕ → ZMod 2) :
    MeasurableSet {x : Z2 | ∀ t, t < L → x (a + t, b) = w t} :=
  measurableSet_setOfPred.2 (Measurable.forall fun t => Measurable.imp measurable_const
    (measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)))

lemma y_congr {k : ℕ} {ω ω' : Ω} (h : ω k = ω' k) (v : ℤ × ℤ) : y k ω v = y k ω' v := by
  unfold y; rw [h]

lemma big_exp (L k : ℕ) (hk : L ≤ k) : L + 1 < 2 ^ (mE k - 1) := by
  have h1 := mE_ge k
  have h2 : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (L + 1) ≤ 2 ^ (mE k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The head coordinates. -/
noncomputable def headPt (a b : ℤ) (L : ℕ) (d : ℕ → ZMod 2) (k : ℕ) : G k :=
  if k < L then 0
  else if d (k - L) = 1 then
    ((((-a - ((k - L : ℕ) : ℤ)) : ℤ) : ZMod (per k)), b0 (per k) (mE k) - (b : ZMod (per k)))
  else ((((-a + 1) : ℤ) : ZMod (per k)), b0 (per k) (mE k) - (b : ZMod (per k)))

lemma y_headPt (a b : ℤ) (L : ℕ) (d : ℕ → ZMod 2) (ω : Ω) (j t : ℕ) (hj : j < L) (ht : t < L)
    (hω : ω (L + j) = headPt a b L d (L + j)) :
    y (L + j) ω (a + t, b) = if d j = 1 ∧ t = j then 1 else 0 := by
  have hm := two_le_mE (L + j)
  have hbig := big_exp L (L + j) (by omega)
  unfold y
  rw [hω, headPt, if_neg (by omega), Nat.add_sub_cancel_left]
  by_cases hd : d j = 1
  · rw [if_pos hd]
    simp only
    have e1 : ((a + (t : ℤ) : ℤ) : ZMod (per (L + j))) + ((-a - (j : ℤ) : ℤ) : ZMod (per (L + j)))
        = (((t : ℤ) - j : ℤ) : ZMod (per (L + j))) := by push_cast; ring
    have e2 : ((b : ℤ) : ZMod (per (L + j))) + (b0 (per (L + j)) (mE (L + j)) - (b : ZMod _))
        = b0 (per (L + j)) (mE (L + j)) := by ring
    rw [e1, e2, torus_unit (p := per (L + j)) rfl hm L j t hbig hj ht]
    simp [hd]
  · rw [if_neg hd]
    simp only
    have e1 : ((a + (t : ℤ) : ℤ) : ZMod (per (L + j))) + ((-a + 1 : ℤ) : ZMod (per (L + j)))
        = (((t : ℤ) + 1 : ℤ) : ZMod (per (L + j))) := by push_cast; ring
    have e2 : ((b : ℤ) : ZMod (per (L + j))) + (b0 (per (L + j)) (mE (L + j)) - (b : ZMod _))
        = b0 (per (L + j)) (mE (L + j)) := by ring
    rw [e1, e2, torus_zero_window (p := per (L + j)) rfl hm L t hbig ht]
    simp [hd]

lemma zmod2_fix (A B : ZMod 2) : A + (if B - A = 1 then 1 else 0) = B := by
  revert A B; decide

/-- Head boxes and one further coordinate multiply (independence for boxes). -/
lemma P_head_inter (s : Finset ℕ) (c : Ω) (k : ℕ) (hk : k ∉ s) (v : ℤ × ℤ) :
    P (Set.pi (s : Set ℕ) (fun i => {c i}) ∩ {ω | y k ω v ≠ 0}) ≤
      dens k * P (Set.pi (s : Set ℕ) (fun i => {c i})) := by
  let S : Set (G k) := {g | torus (per k) ((v.1 : ZMod (per k)) + g.1) ((v.2 : ZMod (per k)) + g.2) ≠ 0}
  let f : ∀ i, Set (G i) := Function.update (fun i => ({c i} : Set (G i))) k S
  have hset : Set.pi (s : Set ℕ) (fun i => {c i}) ∩ {ω | y k ω v ≠ 0} =
      Set.pi ((insert k s : Finset ℕ) : Set ℕ) f := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_pi, mem_coe, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases hi with rfl | hi'
      · simp only [f, Function.update_self]; exact h2
      · simp only [f]; rw [Function.update_of_ne (by rintro rfl; exact hk hi')]; exact h1 i hi'
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (Or.inr hi)
        simp only [f] at this
        rwa [Function.update_of_ne (by rintro rfl; exact hk hi)] at this
      · have := h k (Or.inl rfl)
        simp only [f, Function.update_self] at this
        exact this
  have hbox : P (Set.pi (s : Set ℕ) (fun i => {c i})) = ∏ i ∈ s, unif i {c i} := by
    rw [P, Measure.infinitePi_pi]; intro i _; exact MeasurableSet.of_discrete
  rw [hset, P, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete), prod_insert hk,
    ← P, hbox]
  have hrest : ∏ i ∈ s, unif i (f i) = ∏ i ∈ s, unif i {c i} := by
    refine prod_congr rfl fun i hi => ?_
    simp only [f]; rw [Function.update_of_ne (by rintro rfl; exact hk hi)]
  rw [hrest]
  gcongr
  simp only [f, Function.update_self]
  rw [← P_coord k S]
  exact P_y_ne_zero k v

/-- Every row word has positive mass. -/
lemma nu_rowWord_pos (a b : ℤ) (L : ℕ) (w : ℕ → ZMod 2) :
    0 < nu {x : Z2 | ∀ t, t < L → x (a + t, b) = w t} := by
  set w0 : ℕ → ZMod 2 := fun t => ∑ k ∈ range L, y k 0 (a + t, b)
  set d : ℕ → ZMod 2 := fun t => w t - w0 t
  set c : Ω := headPt a b L d
  set Head : Set Ω := Set.pi (range (L + L) : Set ℕ) (fun k => {c k})
  set Tail : Set Ω := {ω | ∀ n t, t < L → y (L + L + n) ω (a + t, b) = 0}
  -- 1. head ∩ tail lands in the word
  have hsub : Head ∩ Tail ⊆ F ⁻¹' {x : Z2 | ∀ t, t < L → x (a + t, b) = w t} := by
    rintro ω ⟨hH, hT⟩ t ht
    simp only [Head, Set.mem_pi, mem_coe, mem_range, Set.mem_singleton_iff] at hH
    rw [F_eq_sum ω _ (L + L) (fun k hk => by
      have := hT (k - (L + L)) t ht; rwa [Nat.add_sub_cancel' hk] at this), sum_range_add]
    have hfirst : ∑ k ∈ range L, y k ω (a + t, b) = w0 t := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [y_congr (hH k (by omega))]
      refine y_congr ?_ _
      simp [c, headPt, hk]
    have hsecond : ∑ j ∈ range L, y (L + j) ω (a + t, b) = if d t = 1 then 1 else 0 := by
      rw [sum_congr rfl fun j hj => y_headPt a b L d ω j t (mem_range.1 hj) ht
        (hH (L + j) (by have := mem_range.1 hj; omega))]
      rw [show (fun j => if d j = 1 ∧ t = j then (1 : ZMod 2) else 0)
          = fun j => if t = j then (if d t = 1 then 1 else 0) else 0 by
        funext j; by_cases h : t = j <;> simp [h]]
      rw [sum_ite_eq, if_pos (mem_range.2 ht)]
    rw [hfirst, hsecond]
    exact zmod2_fix _ _
  -- 2. mass of the head
  have hHead : P Head = ∏ k ∈ range (L + L), unif k {c k} := by
    rw [P, Measure.infinitePi_pi]; intro i _; exact MeasurableSet.of_discrete
  have hunif0 : ∀ k (g : G k), unif k {g} ≠ 0 := by
    intro k g
    rw [unif_apply, Measure.count_singleton, mul_one]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hHead0 : P Head ≠ 0 := by
    rw [hHead, prod_ne_zero_iff]; exact fun k _ => hunif0 k _
  have hHeadT : P Head ≠ ⊤ := measure_ne_top _ _
  -- 3. head ∩ bad tail
  have hbad : Head \ Tail ⊆ ⋃ n : ℕ, ⋃ t ∈ range L,
      Set.pi (range (L + L) : Set ℕ) (fun k => {c k}) ∩ {ω | y (L + L + n) ω (a + t, b) ≠ 0} := by
    rintro ω ⟨hH, hT⟩
    simp only [Tail, Set.mem_ofPred_eq, not_forall] at hT
    obtain ⟨n, t, ht, hne⟩ := hT
    simp only [Set.mem_iUnion, mem_range]
    exact ⟨n, t, ht, hH, hne⟩
  have hbadP : P (Head \ Tail) ≤ (L : ENNReal) * (2⁻¹ : ENNReal) ^ (L + L + 4) * P Head := by
    refine (measure_mono hbad).trans ((measure_iUnion_le _).trans ?_)
    calc ∑' n, P (⋃ t ∈ range L, Set.pi (range (L + L) : Set ℕ) (fun k => {c k}) ∩
            {ω | y (L + L + n) ω (a + t, b) ≠ 0})
        ≤ ∑' n, ∑ t ∈ range L, dens (L + L + n) * P Head := by
          refine tsum_le_tsum fun n => (measure_biUnion_finset_le _ _).trans ?_
          exact sum_le_sum fun t _ => P_head_inter _ c _ (by simp) _
      _ = ∑' n, (L : ENNReal) * P Head * dens (L + L + n) := by
          congr 1; funext n; rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ = (L : ENNReal) * (2⁻¹ : ENNReal) ^ (L + L + 4) * P Head := by
          rw [ENNReal.tsum_mul_left, tsum_dens_shift]; ring
  have hq : (L : ENNReal) * (2⁻¹ : ENNReal) ^ (L + L + 4) < 1 := by
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)),
      one_mul]
    have : L < 2 ^ (L + L + 4) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast this
  have hpos : 0 < P (Head ∩ Tail) := by
    rw [pos_iff_ne_zero]
    intro h0
    have h1 : P Head ≤ P (Head ∩ Tail) + P (Head \ Tail) := by
      rw [← Set.inter_union_sdiff Head Tail]
      refine (measure_union_le _ _).trans ?_
      simp
    rw [h0, zero_add] at h1
    have h2 := h1.trans hbadP
    have h3 : (L : ENNReal) * (2⁻¹ : ENNReal) ^ (L + L + 4) * P Head < 1 * P Head :=
      (ENNReal.mul_lt_mul_iff_left hHead0 hHeadT).2 hq
    rw [one_mul] at h3
    exact absurd h2 (not_le.2 h3)
  rw [nu, Measure.map_apply measurable_F (measurableSet_rowWord a b L w)]
  exact hpos.trans_le (measure_mono hsub)

end Boyle

namespace Boyle

/-- **Full support.** -/
lemma nu_fullSupport : HasFullSupport nu := by
  intro S x₀ hx₀
  set R : ℕ := ∑ v ∈ S, (v.1.natAbs + v.2.natAbs)
  have hR : ∀ v ∈ S, v.1.natAbs + v.2.natAbs ≤ R := fun v hv =>
    single_le_sum (f := fun v : ℤ × ℤ => v.1.natAbs + v.2.natAbs) (fun _ _ => Nat.zero_le _) hv
  set a : ℤ := -(R : ℤ)
  set W : Set Z2 := {x | ∀ t, t < 4 * R + 1 → x (a + t, a) = x₀ (a + t, a)}
  have hsub : W ∩ X ⊆ {x | ∀ v ∈ S, x v = x₀ v} := by
    rintro x ⟨hW, hx⟩ v hv
    have h1 := hR v hv
    obtain ⟨i, j⟩ := v
    simp only at h1
    have hk : (0 : ℤ) ≤ j + R := by omega
    obtain ⟨k, hk'⟩ : ∃ k : ℕ, j = a + k := ⟨(j + R).toNat, by omega⟩
    rw [hk']
    refine row_det hx hx₀ a k i fun t ht => ?_
    obtain ⟨u, hu⟩ : ∃ u : ℕ, i + t = a + u := ⟨(i + t + R).toNat, by omega⟩
    rw [hu]
    exact hW u (by omega)
  have hW : nu W = nu (W ∩ X) := (measure_inter_conull nu_compl_X).symm
  calc 0 < nu W := nu_rowWord_pos a a (4 * R + 1) (fun t => x₀ (a + t, a))
    _ = nu (W ∩ X) := hW
    _ ≤ _ := measure_mono hsub

end Boyle
