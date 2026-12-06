import Boyle.Measure

/-!
# Ergodicity

A Borel set `B ⊆ Ω` invariant under all diagonal translations `T a b` has `P B ∈ {0, 1}`:
* (CRT) the translations act transitively on every finite sub-product `Π_{i ∈ s} G i`,
  because the periods `per i` are pairwise coprime;
* hence `P(B ∩ C) = P(B) P(C)` for every box `C` on finitely many coordinates
  (all points of the finite sub-product meet `B` in equal mass);
* so `P(B)⁻¹ • P|_B` agrees with `P` on boxes, hence equals `P` (`eq_infinitePi`), and `P B = 1`.
Then `ν = P.map F` is ergodic because `F` is exactly equivariant (`F_T`).
-/

open MeasureTheory Finset

namespace Boyle

open Function in
/-- Chinese remainder theorem for the periods. -/
lemma exists_nat_cast (s : Finset ℕ) (c : ∀ i : s, ZMod (per i)) :
    ∃ a : ℕ, ∀ i : s, ((a : ZMod (per i))) = c i := by
  have hcop : Pairwise (Nat.Coprime on fun i : s => per i) := fun i j h =>
    per_coprime (fun h' => h (Subtype.ext h'))
  have : NeZero (∏ i : s, per i) := ⟨Finset.prod_ne_zero_iff.2 fun i _ => NeZero.ne _⟩
  refine ⟨((ZMod.prodEquivPi (fun i : s => per i) hcop).symm c).val, fun i => ?_⟩
  have := ZMod.prodEquivPi_apply (fun i : s => per i) hcop
    ((ZMod.prodEquivPi (fun i : s => per i) hcop).symm c) i
  rw [RingEquiv.apply_symm_apply, ZMod.castHom_apply, ZMod.cast_eq_val] at this
  exact this.symm

lemma exists_T (s : Finset ℕ) (d : ∀ i : s, G i) :
    ∃ a b : ℕ, ∀ i : s, (((a : ZMod (per i)), (b : ZMod (per i))) : G i) = d i := by
  obtain ⟨a, ha⟩ := exists_nat_cast s (fun i => (d i).1)
  obtain ⟨b, hb⟩ := exists_nat_cast s (fun i => (d i).2)
  exact ⟨a, b, fun i => Prod.ext (ha i) (hb i)⟩

/-- A translation-invariant finite measure on a finite group is a multiple of counting measure. -/
lemma measure_of_transl_inv {H : Type*} [AddCommGroup H] [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] [DiscreteMeasurableSpace H] (ν : Measure H)
    (hν : ∀ d : H, ν.map (· + d) = ν) (E : Set H) :
    ν E = Measure.count E * ν {0} := by
  have h1 : ∀ u : H, ν {u} = ν {0} := fun u => by
    conv_lhs => rw [← hν u]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u)]
    congr 1; ext x; simp
  have : E = (((Set.toFinite E).toFinset : Finset H) : Set H) := by simp
  rw [this, ← sum_measure_singleton, Measure.count_apply_finset]
  simp [h1]

/-- Points of a finite sub-product all meet an invariant set in the same mass, hence
`P (B ∩ C) = P B * P C` for every cylinder `C`. -/
lemma P_inter_cyl (B : Set Ω) (hB : MeasurableSet B) (hT : ∀ a b, T a b ⁻¹' B = B)
    (s : Finset ℕ) (E : Set (∀ i : s, G i)) :
    P (B ∩ s.restrict ⁻¹' E) = P B * P (s.restrict ⁻¹' E) := by
  have hr : Measurable (s.restrict : Ω → ∀ i : s, G i) := Finset.measurable_restrict _
  -- the image measures
  have key : ∀ (C : Set Ω), MeasurableSet C → (∀ a b, T a b ⁻¹' C = C) →
      ∀ E : Set (∀ i : s, G i),
      P (C ∩ s.restrict ⁻¹' E) = Measure.count E *
        ((P.restrict C).map s.restrict) {0} := by
    intro C hC hTC E
    have hinv : ∀ d, ((P.restrict C).map s.restrict).map (· + d) = (P.restrict C).map s.restrict := by
      intro d
      obtain ⟨a, b, hab⟩ := exists_T s d
      have hcomm : (· + d) ∘ (s.restrict : Ω → ∀ i : s, G i) = s.restrict ∘ T a b := by
        funext ω; funext i; simp [T, ← hab i]
      have hmp : MeasurePreserving (T a b) (P.restrict C) (P.restrict C) := by
        have := (T_measurePreserving a b).restrict_preimage hC
        rwa [hTC a b] at this
      rw [Measure.map_map (measurable_of_countable _) hr, hcomm,
        ← Measure.map_map hr (measurable_T a b), hmp.map_eq]
    rw [← measure_of_transl_inv _ hinv E, Measure.map_apply hr (MeasurableSet.of_discrete),
      Measure.restrict_apply (hr (MeasurableSet.of_discrete)), Set.inter_comm]
  have hBE := key B hB hT E
  have hBU := key B hB hT Set.univ
  have h1E := key Set.univ MeasurableSet.univ (fun a b => Set.preimage_univ) E
  have h1U := key Set.univ MeasurableSet.univ (fun a b => Set.preimage_univ) Set.univ
  simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter, measure_univ] at hBE hBU h1E h1U
  set N : ENNReal := Measure.count (Set.univ : Set (∀ i : s, G i))
  set e : ENNReal := Measure.count E
  set x := ((P.restrict B).map s.restrict) {0}
  set z := ((P.restrict Set.univ).map s.restrict) {0}
  have hN0 : N ≠ 0 := Measure.count_ne_zero_iff.2 Set.univ_nonempty
  have hNt : N ≠ ⊤ := by
    simp only [N, ne_eq, Measure.count_apply_eq_top, Set.not_infinite]; exact Set.toFinite _
  rw [hBE, h1E]
  have hx : x = P B / N := by rw [hBU, mul_comm, ENNReal.mul_div_cancel_right hN0 hNt]
  have hz : z = 1 / N := by rw [h1U, mul_comm, ENNReal.mul_div_cancel_right hN0 hNt]
  rw [hx, hz]
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- **Ergodicity of the base.** -/
lemma P_trivial (B : Set Ω) (hB : MeasurableSet B) (hT : ∀ a b, T a b ⁻¹' B = B) :
    P B = 0 ∨ P B = 1 := by
  by_cases h0 : P B = 0
  · exact Or.inl h0
  right
  have hQ : (P B)⁻¹ • P.restrict B = Measure.infinitePi unif := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hbox : Set.pi (s : Set ℕ) t =
        (s.restrict : Ω → ∀ i : s, G i) ⁻¹' (Set.univ.pi fun i : s => t i) := by
      ext ω; simp
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hbox ▸ (Finset.measurable_restrict _)
      (MeasurableSet.of_discrete)), Set.inter_comm, hbox, P_inter_cyl B hB hT, ← hbox,
      ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul, P,
      Measure.infinitePi_pi]
    intro i _; exact ht i
  have := congrArg (fun μ : Measure Ω => μ B) hQ
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, Set.inter_self] at this
  rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)] at this
  rw [P, ← this]

lemma iterate_shiftH_apply (a : ℕ) (x : Z2) (v : ℤ × ℤ) :
    (shiftH^[a] x) v = x (v.1 + a, v.2) := by
  induction a generalizing x with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ_apply, ih]; simp [shiftH]; ring_nf

lemma iterate_shiftV_apply (b : ℕ) (x : Z2) (v : ℤ × ℤ) :
    (shiftV^[b] x) v = x (v.1, v.2 + b) := by
  induction b generalizing x with
  | zero => simp
  | succ b ih => rw [Function.iterate_succ_apply, ih]; simp [shiftV]; ring_nf

lemma preimage_iterate {f : Z2 → Z2} {A : Set Z2} (h : f ⁻¹' A = A) (n : ℕ) :
    f^[n] ⁻¹' A = A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, h]

lemma nu_ergodic : IsErgodic nu := by
  intro A hA hH hV
  rw [nu, Measure.map_apply measurable_F hA]
  refine P_trivial _ (measurable_F hA) fun a b => ?_
  have : F ∘ T a b = shiftH^[a] ∘ shiftV^[b] ∘ F := by
    funext ω; funext v
    simp only [Function.comp_apply, F_T, iterate_shiftH_apply, iterate_shiftV_apply]
  rw [← Set.preimage_comp, this, Set.preimage_comp, Set.preimage_comp, preimage_iterate hH,
    preimage_iterate hV]

end Boyle
