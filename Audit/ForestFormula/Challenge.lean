import Mathlib

/-!
# BKAR forest formula — Mathlib-only Challenge statement

This is the comparator *challenge* surface for the flagship BKAR forest
interpolation theorem
`BKAR.bkar_formula_forestIndex_cube_contributions`
(`BKAR/Formula.lean`).

It imports **only Mathlib**.  It re-states the theorem against a
self-contained Mathlib-only mirror of the repository vocabulary, so that the
statement can be read and checked with no dependency on the BKAR development.
The corresponding `Solution.lean` proves the byte-identical statement from the
repository theorem through explicit bridge lemmas.

The mirror design choices (validated in the X0 design gate) are:

* **Q1 forest index**  — `SimpleGraph.IsAcyclic` on `SimpleGraph.fromEdgeSet`
  (Mathlib's acyclicity), in place of the repository's bespoke
  `IsAcyclicEdgeSet` certificate.
* **Q2 interpolation point** — the path-minimum interpolation `x^F(u)` is
  written in the choice-free threshold / max-connectivity `sSup` (layer-cake)
  form: the largest threshold `s ∈ [0,1]` at which the endpoints of the edge
  stay connected using only couplings `≥ s`.
* **Q3 mixed partial** — verbatim iterated one-dimensional `deriv` over
  `Finset.toList`.
* **Q4 integral** — verbatim Bochner set integral over the unit cube
  `[0,1]^{E(F)}`.

The formula asserts that the value of `ρ` at the all-ones coupling is the sum,
over all acyclic edge subsets `F` of the complete graph on `V`, of
`∫_{[0,1]^{E(F)}} ∂_{E(F)} ρ (x^F(u)) du` (the empty forest contributing
`ρ(0,…,0) = ρ 0`).  The regularity hypothesis `ContDiffHyp` mirrors the
repository's `BKARContDiff = ContDiff ℝ ⊤` — real-analyticity (`C^ω`, the
top of Mathlib's smoothness scale), a strengthening of the classical
`C^{|V|-1}` hypothesis.

## References

* D. Brydges, T. Kennedy, *Mayer expansions and the Hamilton–Jacobi
  equation*, J. Statist. Phys. 48 (1987) 19–49.
* A. Abdesselam, V. Rivasseau, *Trees, forests and jungles: a botanical
  garden for cluster expansions*, in Constructive Physics (Palaiseau 1994),
  Lecture Notes in Physics 446, Springer, 1995.  arXiv:hep-th/9409094.
-/

noncomputable section
open MeasureTheory

namespace BKARMirror

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal unordered pairs = edges of the complete graph on `V`. -/
abbrev Edge (V : Type*) [DecidableEq V] : Type _ := {e : Sym2 V // ¬ e.IsDiag}

noncomputable instance : Fintype (Edge V) := Fintype.ofFinite _

/-- A fixed orientation of an edge (Mathlib `Sym2.out`). -/
def Edge.left  (e : Edge V) : V := e.val.out.1
def Edge.right (e : Edge V) : V := e.val.out.2

/-- The simple graph carried by a finite edge set. -/
def edgeGraph (S : Finset (Edge V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {x : Sym2 V | ∃ e : Edge V, e ∈ S ∧ e.val = x}

/-- Q1: the forest index, indexed by an edge set whose carried graph is acyclic. -/
structure ForestIndex (V : Type*) [Fintype V] [DecidableEq V] where
  edges : Finset (Edge V)
  acyclic : (edgeGraph edges).IsAcyclic

namespace ForestIndex

/-- `ForestIndex V` is a `Fintype` (mirrors the repo's `Classical`-decidable route). -/
noncomputable instance instFintype : Fintype (ForestIndex V) := by
  classical
  letI : DecidablePred (fun S : Finset (Edge V) => (edgeGraph S).IsAcyclic) :=
    fun _ => Classical.propDecidable _
  let e : ForestIndex V ≃ {S : Finset (Edge V) // (edgeGraph S).IsAcyclic} :=
    { toFun := fun F => ⟨F.edges, F.acyclic⟩
      invFun := fun S => ⟨S.1, S.2⟩
      left_inv := by intro F; cases F; rfl
      right_inv := by intro S; cases S; rfl }
  exact Fintype.ofEquiv _ e.symm

end ForestIndex

/-- Look up an edge parameter, defaulting to `1` off the forest. -/
def paramValue (J : ForestIndex V) (u : {e : Edge V // e ∈ J.edges} → ℝ) (e : Edge V) : ℝ :=
  if h : e ∈ J.edges then u ⟨e, h⟩ else 1

/-- The threshold subgraph: edges of `J` whose parameter is `≥ s`. -/
def thresholdGraph (J : ForestIndex V) (u : {e : Edge V // e ∈ J.edges} → ℝ) (s : ℝ) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet {x : Sym2 V | ∃ e : Edge V, e ∈ J.edges ∧ e.val = x ∧ s ≤ paramValue J u e}

/--
Q2: the BKAR interpolation point `x^F(u)_e`, as the largest threshold `s ∈ [0,1]`
at which the endpoints of `e` remain connected using only couplings `≥ s`
(the bottleneck / max-min connectivity value; `sSup ∅ = 0` handles disconnection).
-/
def standardInterp (J : ForestIndex V) (u : {e : Edge V // e ∈ J.edges} → ℝ) :
    Edge V → ℝ :=
  fun e => sSup {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ (thresholdGraph J u s).Reachable e.left e.right}

/-- Replace one edge coordinate (verbatim). -/
def updateCoord (x : Edge V → ℝ) (e : Edge V) (t : ℝ) : Edge V → ℝ := Function.update x e t

/-- Partial derivative along one edge coordinate (verbatim). -/
def partialDeriv (e : Edge V) (ρ : (Edge V → ℝ) → ℝ) (x : Edge V → ℝ) : ℝ :=
  deriv (fun t : ℝ => ρ (updateCoord x e t)) (x e)

/-- Q3: iterated mixed partial along a list of edges (verbatim). -/
def mixedPartialList : List (Edge V) → ((Edge V → ℝ) → ℝ) → (Edge V → ℝ) → ℝ
  | [], ρ => ρ
  | e :: es, ρ => partialDeriv e (mixedPartialList es ρ)

/-- The forest-indexed mixed partial (verbatim: over `Finset.toList`). -/
def mixedPartial (J : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) : (Edge V → ℝ) → ℝ :=
  mixedPartialList J.edges.toList ρ

/-- Q4: the unit cube `[0,1]^{E(J)}`. -/
def unitCube (J : ForestIndex V) : Set ({e : Edge V // e ∈ J.edges} → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

/-- Q4: the ordinary BKAR cube contribution of a forest index (direct, choice-free). -/
def cubeContribution (J : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) : ℝ :=
  ∫ u in unitCube J, mixedPartial J ρ (standardInterp J u)

/-- BKAR smoothness hypothesis (mirror of `BKARContDiff`). -/
def ContDiffHyp (ρ : (Edge V → ℝ) → ℝ) : Prop := ContDiff ℝ (⊤ : WithTop ℕ∞) ρ

/-- **Challenge statement** (Mathlib-only): the BKAR forest interpolation formula. -/
theorem bkar_formula_forestIndex_cube_contributions (ρ : (Edge V → ℝ) → ℝ)
    (hρ : ContDiffHyp ρ) :
    ρ (fun _ => 1) = ∑ J : ForestIndex V, cubeContribution J ρ := by
  sorry

end BKARMirror
