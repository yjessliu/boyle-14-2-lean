# Boyle's Question 14.2 for Ledrappier's three-dot shift: a Lean proof of the negative answer

This repository contains a complete Lean 4 + Mathlib proof that Haar measure is **not** the only invariant ergodic Borel
probability measure of full support on Ledrappier's three-dot shift.


**Update (December 2026).** The repository now also contains a second, stronger theorem, `Boyle.boylePosEntClaim`: a measure with all the properties above that also has positive entropy (at least ½ log 2 for the horizontal and the vertical shift). The original statement `BoyleClaim` is unchanged. See the section below.

## The question

M. Boyle, *Open problems in symbolic dynamics*, Contemp. Math. 469 (2008), §14:

> A seminal example for the study of algebraic symbolic systems has been the Ledrappier 3-dot example. This is the closed
> shift invariant subgroup X of {0,1}^(Z²) consisting of points x such that for all n ∈ Z², x(n) + x(n+(0,1)) + x(n+(1,0)) = 0
> (where of course {0,1} represents Z/2). Basic questions on invariant measures remain open for this system, including the following.
>
> **Question 14.2.** Is Haar measure the only invariant ergodic Borel probability on X with full support?

**Theorem.** No. There is a Borel probability measure on X, invariant under both shifts, ergodic for the Z²-action, giving
positive mass to every nonempty cylinder of X, which is not Haar measure.

## The statement

Everything the theorem depends on is in [`Boyle/Statement.lean`](Boyle/Statement.lean) (it imports only Mathlib):

```lean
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
```

The proof is `theorem boyleClaim : BoyleClaim` at the end of [`Boyle/Main.lean`](Boyle/Main.lean).

Design notes. The measure lives on the ambient space `ℤ × ℤ → ZMod 2` and gives mass 1 to X (X is closed, so this is the
same as a Borel probability on X). Ergodicity is stated with Borel sets invariant under both generators. "Not Haar" is stated
as "not invariant under translation by every element of X": Haar measure of the compact group X has that invariance, so a
measure without it is not Haar. `Statement.lean` also checks that the shifts and translations are measurable (otherwise
`Measure.map` would silently be 0), that X is closed, and a few small examples.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'Boyle.boyleClaim' depends on axioms: [propext, Classical.choice, Quot.sound]

i.e. only Lean's three standard axioms: no `sorry`, no `native_decide`, no added axioms.

## The proof in plain words

1. **Sierpinski tori.** For p = 2^m − 1, the rows of Pascal's triangle mod 2, wrapped around Z/p, give a point of X that is
   periodic with period p in both directions: the row rule is f ↦ f + f(·+1), and by Frobenius its 2^m-th power is
   f ↦ f + f(·+2^m) = f + f(·+1), so the triangle closes up after p rows. At most 3^m of its p² entries are 1
   (doubling argument, no Lucas theorem needed), and one row has exactly two 1s far apart, so every "unit" row window
   and the zero window occur.
2. **The measure.** Take exponents m_k = `Nat.nth Nat.Prime (3k+21)` (the prime with index 3k+21, counting 2 as index 0), so the periods p_k = 2^(m_k) − 1 are pairwise coprime.
   Translate the k-th torus by an independent uniformly random vector and add up all of them. By Borel–Cantelli only
   finitely many tori are nonzero at each site, almost surely, so the sum is a point of X. The measure ν is the law of the sum.
   It is invariant because a random translate of a torus is again a random translate.
3. **Ergodic.** The random translations live on the compact group Π_k (Z/p_k)². Because the p_k are coprime, translations by
   Z² act transitively on every finite sub-product (Chinese remainder theorem). Hence an invariant set meets every
   finite-dimensional cylinder in proportion to its mass, so it is independent of itself and has mass 0 or 1. The summation
   map is exactly equivariant, so ν is ergodic.
4. **Full support.** On X a box pattern is determined by one row word. Any row word w is produced with positive probability:
   fix a few tori to correct the window to w (using the unit windows), and the remaining tori vanish on the window with
   positive probability because their densities are summable.
5. **Not Haar.** ν(x(0,0) = 1) ≤ Σ_k 2^(−k−5) = 1/16, but translating by a period-3 point g of X with g(0,0) = 1 swaps this
   cylinder with its complement, which has mass ≥ 15/16.

| File | Content |
|---|---|
| `Statement.lean` | definitions, `BoyleClaim`, sanity checks |
| `Torus.lean` | Sierpinski torus, three-dot rule, density ≤ 3^m, unit windows |
| `Measure.lean` | parameters, product space, the sum map, Borel–Cantelli, ν(X) = 1, invariance |
| `Ergodic.lean` | Chinese remainder theorem, independence on cylinders, ergodicity |
| `Support.lean` | row word determines the box, full support |
| `Main.lean` | ν is not Haar; the main theorem |

## A positive-entropy strengthening: Lean formalisation

This repository also proves a second frozen claim,
`BoylePosEntClaim`, in `Boyle/Statement.lean`. The original `BoyleClaim` is unchanged and still proved.

### What is proved

`theorem Boyle.boylePosEntClaim : Boyle.BoylePosEntClaim` (at the end of `Boyle/ErgPos.lean`):

```lean
def BoylePosEntClaim : Prop :=
  ∃ μ : Measure Z2, IsProbabilityMeasure μ ∧ μ X = 1 ∧ IsInvariant μ ∧ IsErgodic μ ∧
    HasFullSupport μ ∧ ¬ IsHaar μ ∧
    ENNReal.ofReal (Real.log 2 / 2) ≤ ksEntropy μ shiftH ∧
    ENNReal.ofReal (Real.log 2 / 2) ≤ ksEntropy μ shiftV
```

In words: there is a Borel probability measure on Ledrappier's three-dot shift X that
- is invariant under both shifts,
- is ergodic for the ℤ²-action (every Borel set invariant under both shifts has mass 0 or 1),
- gives positive mass to every nonempty cylinder of X,
- is not Haar measure (it is not invariant under translation by every point of X),
- has Kolmogorov–Sinai entropy at least ½ log 2 for the horizontal shift, and also for the vertical shift.

`X`, `IsInvariant`, `IsErgodic`, `HasFullSupport` and `IsHaar` are the definitions already used by
`BoyleClaim`. The theorem is at the end of `Boyle/ErgPos.lean`.

### The entropy definition (in `Statement.lean`)

Mathlib has no Kolmogorov–Sinai entropy, so the definition is written out:

- A finite measurable partition with at most k cells is a measurable map `f : Z2 → Fin k`. The cell of x is `f x`.
- `partEnt μ g = Σ_b −μ(g⁻¹ b) · log μ(g⁻¹ b)` is the Shannon entropy (natural log) of the partition into
  the level sets of `g`. It uses Mathlib's `Real.negMulLog`.
- `itinerary T f n x = (f x, f (T x), …, f (T^{n−1} x))`. Its level sets are the cells of
  P ∨ T⁻¹P ∨ … ∨ T^{−(n−1)}P.
- `entRel μ T f = liminf_n (1/n) · partEnt μ (itinerary T f n)`, with values in [0, ∞]. For an invariant μ the
  limit exists by subadditivity, so the liminf equals the usual limit. A lower bound on the liminf is the
  strongest form of a lower bound.
- `ksEntropy μ T = sup over k, measurable f : Z2 → Fin k, of entRel μ T f`.

Sanity checks in `Statement.lean`:
- the itinerary of `shiftH` for the partition by x(0,0) reads off row 0;
- a point mass has entropy 0.

### The measure

All of this is in `Boyle/Haar.lean` and `Boyle/Conv.lean`.

- **Haar measure of X (`haarX`).** X is a closed, hence compact, subgroup of `ℤ² → ZMod 2`. We take Mathlib's
  Haar probability measure on it and push it forward to `Z2`.
  - It is invariant under translation by points of X, under both shifts and under the transpose. The shift
    and transpose invariance come from uniqueness of Haar probability measures.
  - Every row word and every column word of length k has Haar mass 2^−k. More generally this holds for any
    probability measure invariant under all translations by points of X.
- **The spreading map.** `spread y` is 0 at sites whose coordinates are both even. At every other site
  (a, b) it equals `y(⌊a/2⌋, ⌊b/2⌋)`. It maps X into X.
- **The four pieces.** `pc c d y = spread y (· + (c, d))` for (c, d) ∈ {0,1}².
- **`muE`** is the average of the four pushforwards `haarX.map (pc c d)`.
  - Mathematically, these four pushforwards are Haar measure on the four sets
    Y^v = {x ∈ X : x = 0 on v + 2ℤ²}.
  - That identification is not formalised and not needed. Lean only uses the definition as an average of
    pushforwards.
- **`mu`** is the pushforward of `muE × ν` under addition, where ν is the measure from `BoyleClaim`.
  So it is the law of W + Y, with W ~ μ_E and Y ~ ν independent.

### How the properties are proved

- **Invariance.** The shift by e₁ turns piece (0, d) into piece (1, d). It turns piece (1, d) into piece
  (0, d) composed with a shift, and that shift preserves Haar. The vertical shift works the same way.
  Addition commutes with the shifts.
- **mu(X) = 1.** X is closed under addition, and μ_E(X) = ν(X) = 1.
- **Full support.** μ(U) = ∫ ν(U − w) dμ_E(w). For w ∈ X the set U − w is a nonempty cylinder of X, so it
  has positive ν-mass.
- **Not Haar.**
  - μ{x(0,0)=1} ≤ μ_E{…} + ν{…} ≤ 3/8 + 1/16 < 1/2. The first piece is 0 at the origin, and the other three
    have mass ½ there.
  - A measure invariant under all X-translations gives this cylinder mass ½, because translation by the
    period-3 point g3 swaps the cylinder with its complement.
- **Entropy.** Use the partition by x(0,0).
  - Its n-step itinerary under `shiftH` is the row-0 word of length n.
  - In each of the four pieces, this word contains ⌊n/2⌋ sites that carry a row word of a Haar-distributed y.
    So every word has μ_E-mass at most 2^−⌊n/2⌋.
  - Since μ(C) = ∫ μ_E(C − y) dν(y), every word also has μ-mass at most 2^−⌊n/2⌋.
  - The min-entropy bound then gives Shannon entropy ≥ ⌊n/2⌋ log 2. Finally ⌊n/2⌋/n → ½.
  - `shiftV` is the same argument with column words.

- **Ergodicity** (`Boyle/ErgPos.lean`). This is not the eigenvalue argument used in the accompanying note.
  The Lean proof uses sets only, with no L² spectral theory.
  - *Reduction to one piece.* Write M = Haar ⊗ P, where P is the law of the random translations defining
    ν. For A invariant under both shifts, μ(A) = M(B), with B = {(y, ω) : pc 0 0 y + F ω ∈ A}. For such A
    the four pieces give equal mass, because
    a shift by e₁ or e₂ turns one piece into another and is absorbed by a translation of ω.
  - *The invariance of B.* If A is invariant, then B is invariant under the two maps
    (shiftH, translate ω by (2,0)) and (shiftV, translate ω by (0,2)).
  - *Ω side.* Let D be a cylinder on finitely many coordinates of ω. Shifting y by a multiple of
    q = ∏ periods leaves D unchanged.
  - *Second-moment lemma.* Suppose the events K_m have mass p and are pairwise independent, and
    M(G ∩ K_m) = c for every m. Then c = p·M(G). The proof expands ‖t·1_G − Σ(1_{K_m} − p)‖² ≥ 0 in L².
  - *Applying it.* Take K_m to be a row cylinder shifted far to the right. Under Haar, row windows that do
    not overlap carry independent uniform words. So M(B ∩ (K × D)) = Haar(K) · M(B ∩ (Z2 × D)).
  - *Back to the Ω side.* D ↦ M(B ∩ (Z2 × D)) is invariant under translations by (2a, 2b). The periods are
    odd and pairwise coprime, so by the Chinese remainder theorem these translations act transitively on
    each finite sub-product. Hence that measure is M(B)·P.
  - *From cylinders to all sets.* On X every finite cylinder is a row cylinder, by `row_det`. Uniqueness
    of measures on π-systems, applied three times (cylinders of y, cylinders of ω, then rectangles), gives
    M(B ∩ R) = M(B)·M(R) for every R. Taking R = B gives M(B) ∈ {0, 1}.

### What is not formalised

- **The exact entropy value h_μ(σ₁) = h_μ(σ₂) = ½ log 2.** Only the lower bound ≥ ½ log 2 is proved.
- **Non-ergodicity of μ for each single shift**.

### How to check

```sh
lake build
lake env lean Axioms.lean
```

The second command prints, for both claims:

    'Boyle.boyleClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Boyle.boylePosEntClaim' depends on axioms: [propext, Classical.choice, Quot.sound]

There is no `sorry`, no `native_decide` and no added axiom.

| File | Content |
|---|---|
| `Statement.lean` | (appended) entropy definitions, `BoylePosEntClaim`, sanity checks |
| `Haar.lean` | Haar on X; invariance; row and column words are uniform |
| `Conv.lean` | spreading map, μ_E, μ; probability, μ(X) = 1, invariance, full support |
| `PosEnt.lean` | not Haar; entropy lower bounds |
| `ErgPos.lean` | second-moment lemma, independence of far row windows, Ω side, ergodicity; `boylePosEntClaim` |

## Credits and context

- The explicit measure (sum of independent random translates of Sierpinski tori with coprime periods) was constructed and
  refereed within an AI-agent research program directed by the author; this repository formalizes that construction.
  The same program also gave a second, non-constructive proof (a Baire-category argument in the closure of
  periodic-orbit measures), not formalized here.
- The idea of getting ergodicity from coprime spectra is in J.-F. Quint, arXiv:0709.0239 (2007), whose measures do not
  have full support.
- M. Einsiedler, Bull. London Math. Soc. 36 (2004), constructs many non-Haar ergodic measures on such systems (supported on
  proper subsets); Boyle (2008) notes that without full support the answer to Question 14.2 is "emphatically" no.

The formalization verifies correctness of the proof; it is not itself a claim of novelty. To our knowledge the negative
answer to Question 14.2 has not appeared in print, but the literature search (AI-run) did not cover every source.

## The paper

The accompanying note is in `paper/` (PDF and LaTeX source); it is posted as aiXiv:2612.02578 (https://aixiv.online/abs/2612.02578).

## Use of generative AI

The construction and proof were found by AI agents (Anthropic Claude models, run in Claude Code) directed by the author in
December 2026, checked by independent AI referee passes, and this Lean formalization was written by an AI agent on
5 December 2026. Literature searches were also AI-run. The author directed the research and is responsible for the content;
trust in the theorem rests on the Lean check above, which anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
