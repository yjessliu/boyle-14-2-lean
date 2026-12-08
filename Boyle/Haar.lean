import Boyle.Main

/-!
# Haar measure on `X`

`X` is a closed (hence compact) subgroup of `Z2`; we take Mathlib's Haar probability measure on the
subtype and push it to `Z2` (`haarX`).  Facts:

* `haarX X = 1`, `haarX` is invariant under translation by every `g ∈ X`;
* `haarX` is invariant under `shiftH`, `shiftV` and the transpose (uniqueness of Haar probability);
* any probability measure invariant under all `X`-translations gives every row word of length `k`
  mass `2^{-k}` (`rowWord_eq`); hence so does `haarX`, and (via the transpose) every column word.
-/

open MeasureTheory Topology Finset

namespace Boyle

/-- `X` as an additive subgroup. -/
def XS : AddSubgroup Z2 where
  carrier := X
  add_mem' {x y} hx hy := by
    intro i j
    have := hx i j; have := hy i j
    simp only [Pi.add_apply]; linear_combination hx i j + hy i j
  zero_mem' := fun i j => by simp
  neg_mem' {x} hx := by
    intro i j
    have := hx i j
    simp only [Pi.neg_apply]; linear_combination -hx i j

lemma mem_XS {x : Z2} : x ∈ XS ↔ x ∈ X := Iff.rfl

lemma isClosed_X : IsClosed X := by
  have : X = ⋂ i : ℤ, ⋂ j : ℤ, {x : Z2 | x (i, j) + x (i + 1, j) + x (i, j + 1) = 0} := by
    ext x; simp [X]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const

instance : CompactSpace XS := isCompact_iff_compactSpace.1 isClosed_X.isCompact

/-- Haar probability on the subgroup. -/
noncomputable def haarS : Measure XS := Measure.addHaarMeasure ⊤

instance : IsProbabilityMeasure haarS := ⟨by
  have := Measure.addHaarMeasure_self (G := XS) (K₀ := ⊤)
  simpa [haarS] using this⟩

instance : haarS.IsAddHaarMeasure := by unfold haarS; infer_instance

/-- **Haar measure of `X`**, as a measure on `Z2`. -/
noncomputable def haarX : Measure Z2 := haarS.map Subtype.val

instance : IsProbabilityMeasure haarX :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance

lemma haarX_X : haarX X = 1 := by
  rw [haarX, Measure.map_apply measurable_subtypeVal measurableSet_X]
  have : (Subtype.val : XS → Z2) ⁻¹' X = Set.univ := by ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact x.2
  rw [this, measure_univ]

lemma haarX_transl (g : Z2) (hg : g ∈ X) : haarX.map (· + g) = haarX := by
  rw [haarX, Measure.map_map (by fun_prop) measurable_subtypeVal]
  have : (· + g) ∘ (Subtype.val : XS → Z2) = Subtype.val ∘ (fun x => (⟨g, hg⟩ : XS) + x) := by
    funext x; simp [add_comm]
  rw [this, ← Measure.map_map measurable_subtypeVal (by fun_prop),
    map_add_left_eq_self]

/-- A continuous additive automorphism of `Z2` preserving `X` (both ways) preserves `haarX`. -/
lemma haarX_map_of_equiv (f fi : Z2 → Z2) (hf : Continuous f) (hfi : Continuous fi)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hl : ∀ x, fi (f x) = x) (hr : ∀ x, f (fi x) = x)
    (hX : ∀ x ∈ X, f x ∈ X) (hXi : ∀ x ∈ X, fi x ∈ X) : haarX.map f = haarX := by
  let e : XS ≃ₜ+ XS :=
    { toFun := fun x => ⟨f x.1, hX x.1 x.2⟩
      invFun := fun x => ⟨fi x.1, hXi x.1 x.2⟩
      left_inv := fun x => Subtype.ext (hl x.1)
      right_inv := fun x => Subtype.ext (hr x.1)
      map_add' := fun x y => Subtype.ext (hadd x.1 y.1)
      continuous_toFun := (hf.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hfi.comp continuous_subtypeVal).subtype_mk _ }
  have he : Measurable e := e.continuous.measurable
  have : IsProbabilityMeasure (haarS.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have h1 : haarS.map e = haarS := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  rw [haarX, Measure.map_map hf.measurable measurable_subtypeVal]
  have : f ∘ (Subtype.val : XS → Z2) = Subtype.val ∘ e := rfl
  rw [this, ← Measure.map_map measurable_subtypeVal he, h1]

lemma haarX_shiftH : haarX.map shiftH = haarX := by
  refine haarX_map_of_equiv shiftH (fun x v => x (v.1 - 1, v.2)) (by unfold shiftH; fun_prop)
    (by fun_prop) (fun x y => rfl) (fun x => ?_) (fun x => ?_) (fun x hx i j => ?_)
    (fun x hx i j => ?_)
  · funext v; simp [shiftH]
  · funext v; simp [shiftH]
  · simpa [shiftH] using hx (i + 1) j
  · simpa using hx (i - 1) j

lemma haarX_shiftV : haarX.map shiftV = haarX := by
  refine haarX_map_of_equiv shiftV (fun x v => x (v.1, v.2 - 1)) (by unfold shiftV; fun_prop)
    (by fun_prop) (fun x y => rfl) (fun x => ?_) (fun x => ?_) (fun x hx i j => ?_)
    (fun x hx i j => ?_)
  · funext v; simp [shiftV]
  · funext v; simp [shiftV]
  · simpa [shiftV] using hx i (j + 1)
  · simpa using hx i (j - 1)

/-- Transpose. -/
def transp (x : Z2) : Z2 := fun v => x (v.2, v.1)

lemma transp_mem {x : Z2} (hx : x ∈ X) : transp x ∈ X := by
  intro i j
  have := hx j i
  simp only [transp]
  linear_combination this

lemma haarX_transp : haarX.map transp = haarX :=
  haarX_map_of_equiv transp transp (by unfold transp; fun_prop) (by unfold transp; fun_prop)
    (fun x y => rfl) (fun x => rfl) (fun x => rfl) (fun x hx => transp_mem hx)
    (fun x hx => transp_mem hx)

/-! ## Row words are uniform under translation-invariant measures -/

/-- The row word of length `k` at `(a, b)`. -/
def rowW (a b : ℤ) (k : ℕ) (x : Z2) : Fin k → ZMod 2 := fun t => x (a + t, b)

lemma measurable_rowW (a b : ℤ) (k : ℕ) : Measurable (rowW a b k) := by
  unfold rowW; fun_prop

/-- Every row word occurs in `X` (from `nu_rowWord_pos`). -/
lemma exists_X_rowW (a b : ℤ) (k : ℕ) (w : Fin k → ZMod 2) : ∃ g ∈ X, rowW a b k g = w := by
  set d : ℕ → ZMod 2 := fun t => if h : t < k then w ⟨t, h⟩ else 0
  have hpos := nu_rowWord_pos a b k d
  have : nu ({x : Z2 | ∀ t, t < k → x (a + t, b) = d t} ∩ X) ≠ 0 := by
    rw [measure_inter_conull nu_compl_X]; exact hpos.ne'
  obtain ⟨g, hg, hgX⟩ := nonempty_of_measure_ne_zero this
  refine ⟨g, hgX, funext fun t => ?_⟩
  have := hg t t.2
  simp only [rowW, this, d, dif_pos t.2]

lemma card_words (k : ℕ) : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  simp [ZMod.card]

/-- Any probability measure invariant under all `X`-translations gives each row word mass `2^{-k}`. -/
lemma rowWord_eq (m : Measure Z2) [IsProbabilityMeasure m] (hm : ∀ g ∈ X, m.map (· + g) = m)
    (a b : ℤ) (k : ℕ) (w : Fin k → ZMod 2) : m (rowW a b k ⁻¹' {w}) = (2 ^ k)⁻¹ := by
  have hmeas : ∀ w : Fin k → ZMod 2, MeasurableSet (rowW a b k ⁻¹' {w}) := fun w =>
    measurable_rowW a b k (measurableSet_singleton w)
  have heq : ∀ w', m (rowW a b k ⁻¹' {w'}) = m (rowW a b k ⁻¹' {w}) := by
    intro w'
    obtain ⟨g, hg, hgw⟩ := exists_X_rowW a b k (w' - w)
    conv_lhs => rw [← hm g hg]
    rw [Measure.map_apply (by fun_prop) (hmeas w')]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have : rowW a b k (x + g) = rowW a b k x + rowW a b k g := rfl
    rw [this, hgw]
    constructor
    · intro h; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
    · intro h; rw [h]; abel
  have hsum : ∑ w' : Fin k → ZMod 2, m (rowW a b k ⁻¹' {w'}) = 1 := by
    rw [sum_measure_preimage_singleton _ (fun w' _ => hmeas w')]
    simp
  simp_rw [heq, Finset.sum_const, Finset.card_univ, card_words, nsmul_eq_mul] at hsum
  push_cast at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)

lemma haarX_rowW (a b : ℤ) (k : ℕ) (w : Fin k → ZMod 2) :
    haarX (rowW a b k ⁻¹' {w}) = (2 ^ k)⁻¹ :=
  rowWord_eq haarX haarX_transl a b k w

/-- The column word of length `k` at `(a, b)`. -/
def colW (a b : ℤ) (k : ℕ) (x : Z2) : Fin k → ZMod 2 := fun t => x (a, b + t)

lemma haarX_colW (a b : ℤ) (k : ℕ) (w : Fin k → ZMod 2) :
    haarX (colW a b k ⁻¹' {w}) = (2 ^ k)⁻¹ := by
  have h1 : colW a b k = rowW b a k ∘ transp := rfl
  rw [h1, Set.preimage_comp, ← Measure.map_apply (by unfold transp; fun_prop)
    (measurable_rowW b a k (measurableSet_singleton w)), haarX_transp, haarX_rowW]

end Boyle
