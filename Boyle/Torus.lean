import Mathlib

/-!
# The Sierpinski torus (building block of the measure)

For `p = 2^m - 1` we work with row words on `ℤ/p`, i.e. functions `ZMod p → ZMod 2`.
The three-dot rule `x(i,j+1) = x(i,j) + x(i+1,j)` acts on rows as `ψ f (a) = f a + f (a+1)`.
* `row p e = ψ^e δ₀` (Pascal's triangle mod 2, wrapped around `ℤ/p`);
* `torus p a b = row p (b.val + 1) a` is a `p × p`-periodic point of Ledrappier's shift
  (`torus_rule`), because `ψ^{p+1} = ψ^{2^m} = id + translation by 2^m = ψ` (Frobenius);
* it has at most `3^m` nonzero entries out of `p²` (`card_torus_ne_zero`);
* its row `b₀ = 2^{m-1} - 1` is `δ₀ + δ_{-2^{m-1}}`, which realises every unit window and the zero
  window of length `L` when `L + 1 < 2^{m-1}` (`torus_unit`, `torus_zero_window`).
-/

open Finset

namespace Boyle

variable {p : ℕ}

/-- One step of the row rule: `(ψ f)(a) = f(a) + f(a+1)`. -/
def psi (f : ZMod p → ZMod 2) : ZMod p → ZMod 2 := fun a => f a + f (a + 1)

/-- The row with a single `1` at `0`. -/
def delta0 : ZMod p → ZMod 2 := fun a => if a = 0 then 1 else 0

/-- Translate of a row. -/
def transl (c : ZMod p) (f : ZMod p → ZMod 2) : ZMod p → ZMod 2 := fun a => f (a + c)

/-- `row p e = ψ^e δ₀`. -/
def row (p : ℕ) (e : ℕ) : ZMod p → ZMod 2 := psi^[e] delta0

/-- The Sierpinski torus: entry `(a, b)` is entry `a` of row `b.val + 1`. -/
def torus (p : ℕ) (a b : ZMod p) : ZMod 2 := row p (b.val + 1) a

lemma psi_add (f g : ZMod p → ZMod 2) : psi (f + g) = psi f + psi g := by
  funext a; simp only [psi, Pi.add_apply]; ring

lemma iterate_psi_add (n : ℕ) (f g : ZMod p → ZMod 2) :
    psi^[n] (f + g) = psi^[n] f + psi^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, psi_add, ih]

lemma psi_transl (c : ZMod p) (f : ZMod p → ZMod 2) : psi (transl c f) = transl c (psi f) := by
  funext a; simp only [psi, transl]; ring_nf

lemma iterate_psi_transl (n : ℕ) (c : ZMod p) (f : ZMod p → ZMod 2) :
    psi^[n] (transl c f) = transl c (psi^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, psi_transl, ih]

lemma transl_add (c : ZMod p) (f g : ZMod p → ZMod 2) :
    transl c (f + g) = transl c f + transl c g := rfl

lemma transl_transl (c d : ZMod p) (f : ZMod p → ZMod 2) :
    transl c (transl d f) = transl (d + c) f := by
  funext a; simp only [transl]; ring_nf

/-- Frobenius: `ψ^{2^k} f = f + (f translated by 2^k)`. -/
lemma iterate_psi_two_pow (k : ℕ) (f : ZMod p → ZMod 2) :
    psi^[2 ^ k] f = f + transl ((2 ^ k : ℕ) : ZMod p) f := by
  induction k generalizing f with
  | zero => funext a; simp [psi, transl]
  | succ k ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih (psi^[2 ^ k] f), ih f, transl_add,
      transl_transl]
    funext a
    simp only [Pi.add_apply, Nat.cast_add]
    have : transl ((2 ^ k : ℕ) : ZMod p) f a + transl ((2 ^ k : ℕ) : ZMod p) f a = 0 :=
      CharTwo.add_self_eq_zero _
    linear_combination this

lemma row_succ (e : ℕ) : row p (e + 1) = psi (row p e) := Function.iterate_succ_apply' _ _ _

lemma row_two_pow (k : ℕ) : row p (2 ^ k) = delta0 + transl ((2 ^ k : ℕ) : ZMod p) delta0 :=
  iterate_psi_two_pow k _

/-! ## The torus is a point of Ledrappier's shift -/

section rule

variable {m : ℕ} (hp : p = 2 ^ m - 1) (hm : 2 ≤ m)
include hp hm

lemma two_pow_eq : 2 ^ m = p + 1 := by
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

lemma p_ge_three : 3 ≤ p := by
  have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

lemma row_wrap : row p (p + 1) = row p 1 := by
  have h2 := two_pow_eq hp hm
  rw [← h2, row_two_pow]
  have hc : ((2 ^ m : ℕ) : ZMod p) = 1 := by rw [h2]; push_cast; simp
  rw [hc]
  funext a; simp [row, psi, transl]

lemma torus_rule (a b : ZMod p) : torus p a (b + 1) = torus p a b + torus p (a + 1) b := by
  have h3 := p_ge_three hp hm
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hb := ZMod.val_lt b
  have hv : (b + 1).val = (b.val + 1) % p := by rw [ZMod.val_add, ZMod.val_one]
  unfold torus
  by_cases h : b.val + 1 < p
  · rw [hv, Nat.mod_eq_of_lt h, row_succ]; rfl
  · have he : b.val + 1 = p := by omega
    rw [hv, he, Nat.mod_self, zero_add, ← row_wrap hp hm, row_succ]; rfl

/-- Every translate of the torus, read on `ℤ²`, satisfies the three-dot rule. -/
lemma torus_three_dot (c₁ c₂ : ZMod p) (i j : ℤ) :
    torus p ((i : ZMod p) + c₁) ((j : ZMod p) + c₂)
      + torus p (((i + 1 : ℤ) : ZMod p) + c₁) ((j : ZMod p) + c₂)
      + torus p ((i : ZMod p) + c₁) (((j + 1 : ℤ) : ZMod p) + c₂) = 0 := by
  have e1 : ((i + 1 : ℤ) : ZMod p) + c₁ = ((i : ZMod p) + c₁) + 1 := by push_cast; ring
  have e2 : ((j + 1 : ℤ) : ZMod p) + c₂ = ((j : ZMod p) + c₂) + 1 := by push_cast; ring
  rw [e1, e2, torus_rule hp hm]
  ring_nf
  reduce_mod_char

end rule

/-! ## Density of the torus -/

/-- Number of nonzero entries of a row. -/
def supp (f : ZMod p → ZMod 2) [NeZero p] : ℕ := (univ.filter (fun a => f a ≠ 0)).card

section density

variable [NeZero p]

lemma supp_add_le (f g : ZMod p → ZMod 2) : supp (f + g) ≤ supp f + supp g := by
  unfold supp
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro a ha
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at ha ⊢
  by_contra h
  push Not at h
  exact ha (by rw [h.1, h.2, add_zero])

lemma supp_transl (c : ZMod p) (f : ZMod p → ZMod 2) : supp (transl c f) = supp f := by
  unfold supp transl
  refine card_nbij' (· + c) (· - c) ?_ ?_ ?_ ?_ <;> intro a ha <;> simp_all

lemma supp_row_two_pow_add (j e : ℕ) : supp (row p (2 ^ j + e)) ≤ 2 * supp (row p e) := by
  have : row p (2 ^ j + e) = row p e + transl ((2 ^ j : ℕ) : ZMod p) (row p e) := by
    rw [add_comm, row, Function.iterate_add_apply, iterate_psi_two_pow, iterate_psi_add,
      iterate_psi_transl]; rfl
  rw [this]
  refine (supp_add_le _ _).trans ?_
  rw [supp_transl]; omega

lemma sum_supp_row (j : ℕ) : ∑ e ∈ range (2 ^ j), supp (row p e) ≤ 3 ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero, range_one, sum_singleton]
    unfold supp row
    refine (card_le_card (t := ({0} : Finset (ZMod p))) ?_).trans (by simp)
    intro a ha
    simp only [Finset.mem_filter, mem_univ, true_and, delta0, Function.iterate_zero, id] at ha
    simp only [mem_singleton]
    by_contra h
    simp [h] at ha
  | succ j ih =>
    rw [pow_succ, mul_two, sum_range_add, pow_succ]
    have : ∑ e ∈ range (2 ^ j), supp (row p (2 ^ j + e)) ≤ ∑ e ∈ range (2 ^ j), 2 * supp (row p e) :=
      sum_le_sum fun e _ => supp_row_two_pow_add j e
    rw [← mul_sum] at this
    omega

lemma card_torus_ne_zero {m : ℕ} (hp : p = 2 ^ m - 1) :
    (univ.filter (fun g : ZMod p × ZMod p => torus p g.1 g.2 ≠ 0)).card ≤ 3 ^ m := by
  have h1 : (univ.filter (fun g : ZMod p × ZMod p => torus p g.1 g.2 ≠ 0)).card
      = ∑ b : ZMod p, supp (row p (b.val + 1)) := by
    rw [card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun b _ => ?_
    rw [supp, card_filter]; rfl
  rw [h1]
  have h2 : ∑ b : ZMod p, supp (row p (b.val + 1))
      = ∑ e ∈ univ.image (fun b : ZMod p => b.val + 1), supp (row p e) := by
    rw [sum_image]
    intro x _ y _ h
    exact ZMod.val_injective p (by simpa using h)
  rw [h2]
  refine le_trans (sum_le_sum_of_subset ?_) (sum_supp_row m)
  intro e he
  simp only [mem_image, mem_univ, true_and] at he
  obtain ⟨b, rfl⟩ := he
  have := ZMod.val_lt b
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  simp only [mem_range]; omega

end density

/-! ## Unit windows -/

section unit

variable {m : ℕ} (hp : p = 2 ^ m - 1) (hm : 2 ≤ m)
include hp hm

/-- The special row index `b₀ = 2^{m-1} - 1`. -/
def b0 (p m : ℕ) : ZMod p := ((2 ^ (m - 1) - 1 : ℕ) : ZMod p)

lemma two_pow_pred : 2 ^ m = 2 * 2 ^ (m - 1) := by
  rw [← pow_succ']; congr 1; omega

lemma torus_b0 (a : ZMod p) :
    torus p a (b0 p m) = (if a = 0 then 1 else 0) +
      (if a + ((2 ^ (m - 1) : ℕ) : ZMod p) = 0 then 1 else 0) := by
  have h2 := two_pow_pred hp hm
  have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hv : (b0 p m).val = 2 ^ (m - 1) - 1 := ZMod.val_cast_of_lt (by omega)
  unfold torus
  rw [hv, Nat.sub_add_cancel h1, row_two_pow]
  simp [delta0, transl]

lemma int_not_dvd (x : ℤ) (h0 : 0 < x) (h1 : x < p) : ¬ (p : ℤ) ∣ x := by
  intro h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_of_pos h0]; exact h1)
  omega

/-- Row `b₀` of the torus realises the unit window `e_j` at offset `-j`. -/
lemma torus_unit (L j t : ℕ) (hL : L + 1 < 2 ^ (m - 1)) (hj : j < L) (ht : t < L) :
    torus p (((t : ℤ) - j : ℤ) : ZMod p) (b0 p m) = if t = j then 1 else 0 := by
  have h2 := two_pow_pred hp hm
  have hpz : (p : ℤ) = 2 * (2 ^ (m - 1) : ℕ) - 1 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  rw [torus_b0 hp hm]
  have e : ((((t : ℤ) - j : ℤ) : ZMod p) + ((2 ^ (m - 1) : ℕ) : ZMod p))
      = ((((t : ℤ) - j + (2 ^ (m - 1) : ℕ) : ℤ)) : ZMod p) := by push_cast; ring
  rw [e]
  have hB : ¬ (((((t : ℤ) - j + (2 ^ (m - 1) : ℕ) : ℤ)) : ZMod p) = 0) := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact int_not_dvd hp hm _ (by omega) (by omega)
  rw [if_neg hB, add_zero]
  by_cases htj : t = j
  · subst htj; simp
  · rw [if_neg htj, if_neg]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [abs_lt]; constructor <;> omega)
    omega

/-- Row `b₀` of the torus has the zero window at offset `1`. -/
lemma torus_zero_window (L t : ℕ) (hL : L + 1 < 2 ^ (m - 1)) (ht : t < L) :
    torus p (((t : ℤ) + 1 : ℤ) : ZMod p) (b0 p m) = 0 := by
  have h2 := two_pow_pred hp hm
  have hpz : (p : ℤ) = 2 * (2 ^ (m - 1) : ℕ) - 1 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  rw [torus_b0 hp hm]
  have e : ((((t : ℤ) + 1 : ℤ) : ZMod p) + ((2 ^ (m - 1) : ℕ) : ZMod p))
      = ((((t : ℤ) + 1 + (2 ^ (m - 1) : ℕ) : ℤ)) : ZMod p) := by push_cast; ring
  rw [e]
  rw [if_neg, if_neg]
  · simp
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact int_not_dvd hp hm _ (by omega) (by omega)
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact int_not_dvd hp hm _ (by omega) (by omega)

end unit

end Boyle
