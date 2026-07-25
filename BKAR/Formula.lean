import BKAR.OrderedAssembly.ForestIndexCube
import BKAR.OrderedAssembly.AllBranchesSmoothness

/-! # The BKAR forest interpolation formula

Main results.  For a finite vertex set `V` and `ρ : (Edge V → ℝ) → ℝ`
real-analytic on the edge-coupling space (`BKARContDiff`), the flagship
theorem
`bkar_formula_forestIndex_cube_contributions` states

  `ρ oneConfig = ∑ I : ForestIndex V, I.cubeContribution ρ`,

that is: the value of `ρ` at the all-ones coupling is the sum, over all
acyclic edge sets `F` on `V`, of `∫_{[0,1]^{E(F)}} ∂_{E(F)} ρ (x^F(u)) du`,
where `∂_{E(F)}` is the mixed partial derivative in the edge variables of
`F` and the interpolation point `x^F(u)` assigns to each edge the minimum
of `u` along the unique forest path between its endpoints (`0` across
components); the empty forest contributes `ρ zeroConfig`.  Variants:
support/order sector forms, reached-forest sector forms with proved
choice-independence, and the form with the empty sector split off
(`bkar_formula_nonempty`).

The formalization assumes real-analyticity (`ContDiff ℝ ⊤`, that is `C^ω`)
where the classical statement needs only `C^{|V|-1}` — a deliberate
strengthening of the hypothesis.

## References

* D. Brydges, T. Kennedy, *Mayer expansions and the Hamilton–Jacobi
  equation*, J. Statist. Phys. 48 (1987) 19–49.
* A. Abdesselam, V. Rivasseau, *Trees, forests and jungles: a botanical
  garden for cluster expansions*, in Constructive Physics (Palaiseau 1994),
  Lecture Notes in Physics 446, Springer, 1995.  arXiv:hep-th/9409094.
-/

noncomputable section

namespace BKAR

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The scalar BKAR identity in the support/order form produced by the ordered
assembly. The empty forest sector is included in
`Forest.rootBoundarySupportOrderContribution` and contributes `ρ zeroConfig`.
-/
private theorem bkar_formula_with_choices
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => Finset.sum (Forest.edgeSetOrders I.edges)
          (fun order =>
            Forest.rootBoundarySupportOrderContribution choices ρ I order)) :=
  BKARContDiff.rho_oneConfig_eq_sum_rootBoundarySupportOrderContribution_of_contDiff
    hρ choices

/--
Canonical-rich-forest sector form of BKAR: for each support/order sector, use
the rich forest reached by following that order through the chosen active
extension data.
-/
private theorem bkar_formula_reached_forests_with_choices
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => Finset.sum (Forest.edgeSetOrders I.edges).attach
          (fun order =>
            (Forest.reachedForestForSupportOrder choices I order).orderedContribution
              order.val ρ)) := by
  rw [bkar_formula_with_choices choices ρ hρ]
  apply Finset.sum_congr rfl
  intro I _
  exact
    Forest.sum_rootBoundarySupportOrderContribution_eq_sum_reachedForestForSupportOrder
      choices I ρ

/--
Canonical-rich closed-sector form of BKAR: via the simplex-sector conversion,
every recursive ordered simplex contribution of
`bkar_formula_reached_forests_with_choices` has been converted to the
corresponding ordered cube-sector set integral for the rich forest reached by
that support/order.
-/
private theorem bkar_formula_reached_forest_cube_sectors_with_choices
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => Finset.sum (Forest.edgeSetOrders I.edges).attach
          (fun order =>
            (Forest.reachedForestForSupportOrder choices I order).orderedCubeSectorContribution
              order.val ρ)) := by
  rw [bkar_formula_reached_forests_with_choices choices ρ hρ]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro order _
  exact
    Forest.orderedContribution_eq_orderedCubeSectorContribution_of_contDiff
      (Forest.reachedForestForSupportOrder choices I order)
      (Forest.reachedForestForSupportOrder_order_mem_edgeOrders choices I order)
      ρ hρ

/--
The final closed-sector right-hand side, still written using the rich forest
reached by the chosen active-extension system in each support/order sector.
-/
def reachedForestCubeSectorSum
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (ForestIndex V))
    (fun I => Finset.sum (Forest.edgeSetOrders I.edges).attach
      (fun order =>
        (Forest.reachedForestForSupportOrder choices I order).orderedCubeSectorContribution
          order.val ρ))

private theorem reachedForestCubeSectorSum_eq
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    reachedForestCubeSectorSum choices ρ = ρ oneConfig :=
  (bkar_formula_reached_forest_cube_sectors_with_choices choices ρ hρ).symm

/-- Compact public form of the closed-sector reached-rich BKAR identity. -/
private theorem bkar_formula_reached_forest_cube_sector_sum_with_choices
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig = reachedForestCubeSectorSum choices ρ :=
  bkar_formula_reached_forest_cube_sectors_with_choices choices ρ hρ

/--
Canonical reached-rich cube contribution sum: one ordinary cube integral for
the canonical rich representative over each support.
-/
def canonicalReachedForestCubeContributionSum
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (ForestIndex V))
    (fun I =>
      (Forest.canonicalReachedForestForSupport choices I).cubeContribution ρ)

/--
Folded BKAR formula: by the unit-cube partition step, the reached
support/order cube sectors have been sectorwise canonicalized and folded into
one ordinary cube contribution for each support.
-/
private theorem bkar_formula_canonical_reached_cube_contributions_with_choices
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig = canonicalReachedForestCubeContributionSum choices ρ := by
  rw [bkar_formula_reached_forest_cube_sectors_with_choices choices ρ hρ]
  rw [canonicalReachedForestCubeContributionSum]
  apply Finset.sum_congr rfl
  intro I _hI
  exact
    Forest.sum_reachedForestForSupportOrder_orderedCubeSectorContribution_eq_canonicalReachedForestForSupport_cubeContribution
      choices I ρ hρ

private theorem canonicalReachedForestCubeContributionSum_eq
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    canonicalReachedForestCubeContributionSum choices ρ = ρ oneConfig :=
  (bkar_formula_canonical_reached_cube_contributions_with_choices
    choices ρ hρ).symm

/--
Support-sum form, with the right-hand side expressed directly
through the forest index rather than through a reached rich representative.
-/
private theorem bkar_formula_forestIndex_cube_contributions_with_choices
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => I.cubeContribution ρ) := by
  rw [bkar_formula_canonical_reached_cube_contributions_with_choices
    choices ρ hρ]
  rw [canonicalReachedForestCubeContributionSum]
  apply Finset.sum_congr rfl
  intro I _hI
  exact (I.cubeContribution_eq_canonicalReachedForestForSupport
    choices ρ hρ).symm

/--
The total reached-rich closed-sector sum is independent of the auxiliary rich
active-extension choices. This is the honest global choice-independence fact
available from the proved BKAR identity without assuming path-data
proof-irrelevance for individual same-edge rich forests.
-/
theorem reachedForestCubeSectorSum_choice_independent
    (choices₁ choices₂ : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    reachedForestCubeSectorSum choices₁ ρ =
      reachedForestCubeSectorSum choices₂ ρ := by
  rw [reachedForestCubeSectorSum_eq choices₁ ρ hρ,
    reachedForestCubeSectorSum_eq choices₂ ρ hρ]

/--
The folded canonical reached-rich cube contribution sum is also independent
of the auxiliary active-extension choices.
-/
theorem canonicalReachedForestCubeContributionSum_choice_independent
    (choices₁ choices₂ : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    canonicalReachedForestCubeContributionSum choices₁ ρ =
      canonicalReachedForestCubeContributionSum choices₂ ρ := by
  rw [canonicalReachedForestCubeContributionSum_eq choices₁ ρ hρ,
    canonicalReachedForestCubeContributionSum_eq choices₂ ρ hρ]

/--
For a fixed choice system and support, the canonical reached representative's
usual cube contribution is exactly the sum over all ordered sectors of that
same representative.
-/
theorem canonicalReachedForestForSupport_cubeContribution_eq_sum_edgeSetOrders
    (choices : Forest.ActiveExtensionChoice V)
    (I : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    (Forest.canonicalReachedForestForSupport choices I).cubeContribution ρ =
      Finset.sum (Forest.edgeSetOrders I.edges)
        (fun order =>
          (Forest.canonicalReachedForestForSupport choices I).orderedCubeSectorContribution
            order ρ) := by
  exact
    (Forest.sum_edgeSetOrders_orderedCubeSectorContribution_eq_cubeContribution_canonicalReachedForestForSupport
      choices I ρ hρ).symm

/--
The same scalar BKAR identity with the empty support/order sector split off as
`ρ zeroConfig`.
-/
private theorem bkar_formula_nonempty_with_choices
    (choices : Forest.ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      ρ zeroConfig +
        Finset.sum
          ((Finset.univ : Finset (ForestIndex V)).filter
            (fun I => I.edges ≠ ∅))
          (fun I => Finset.sum (Forest.edgeSetOrders I.edges)
            (fun order =>
              Forest.boundarySupportOrderTreeFiber choices (Forest.empty V)
                [] [] 1 I order ρ)) :=
  BKARContDiff.rho_oneConfig_eq_zeroConfig_add_sum_boundarySupportOrderTreeFiber_filter_edges_ne_empty_of_contDiff
    hρ choices

/--
Public scalar BKAR theorem. The statement is uniform in the auxiliary rich
forest-extension choices made by the ordered assembly.
-/
theorem bkar_formula
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ∀ choices : Forest.ActiveExtensionChoice V,
      ρ oneConfig =
        Finset.sum (Finset.univ : Finset (ForestIndex V))
          (fun I => Finset.sum (Forest.edgeSetOrders I.edges)
            (fun order =>
              Forest.rootBoundarySupportOrderContribution choices ρ I order)) :=
  fun choices => bkar_formula_with_choices choices ρ hρ

/--
Public canonical-rich-forest sector form. This removes the existential rich
forest bridge from each sector by choosing the forest reached by the canonical
order follower.
-/
theorem bkar_formula_reached_forests
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ∀ choices : Forest.ActiveExtensionChoice V,
      ρ oneConfig =
        Finset.sum (Finset.univ : Finset (ForestIndex V))
          (fun I => Finset.sum (Forest.edgeSetOrders I.edges).attach
            (fun order =>
              (Forest.reachedForestForSupportOrder choices I order).orderedContribution
                order.val ρ)) :=
  fun choices => bkar_formula_reached_forests_with_choices choices ρ hρ

/--
Public canonical-rich closed-sector form. The rich forest choice remaining in
the sector integrand is removed by the canonicalized forms below (see
`bkar_formula_forestIndex_cube_contributions`).
-/
theorem bkar_formula_reached_forest_cube_sectors
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ∀ choices : Forest.ActiveExtensionChoice V,
      ρ oneConfig =
        Finset.sum (Finset.univ : Finset (ForestIndex V))
          (fun I => Finset.sum (Forest.edgeSetOrders I.edges).attach
            (fun order =>
              (Forest.reachedForestForSupportOrder choices I order).orderedCubeSectorContribution
                order.val ρ)) :=
  fun choices => bkar_formula_reached_forest_cube_sectors_with_choices choices ρ hρ

/--
Public compact reached-rich closed-sector form. The accompanying theorem
`reachedForestCubeSectorSum_choice_independent` proves that the right-hand
side is independent of the auxiliary rich active-extension choices.
-/
theorem bkar_formula_reached_forest_cube_sector_sum
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ∀ choices : Forest.ActiveExtensionChoice V,
      ρ oneConfig = reachedForestCubeSectorSum choices ρ :=
  fun choices => bkar_formula_reached_forest_cube_sector_sum_with_choices choices ρ hρ

/--
Public folded canonical-rich cube-contribution BKAR form. This is the
support-indexed sum, modulo the still-explicit choice of rich
representatives used to realize each abstract forest support.
-/
theorem bkar_formula_canonical_reached_cube_contributions
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ∀ choices : Forest.ActiveExtensionChoice V,
      ρ oneConfig = canonicalReachedForestCubeContributionSum choices ρ :=
  fun choices =>
    bkar_formula_canonical_reached_cube_contributions_with_choices
      choices ρ hρ

/--
Forest-index cube-contribution BKAR form under the sole remaining structural
existence witness: a global active-extension choice system. The conclusion has
the final support-indexed right-hand side; the public theorem below
constructs this witness from the forest API.
-/
private theorem bkar_formula_forestIndex_cube_contributions_of_nonempty_choices
    (hchoices : Nonempty (Forest.ActiveExtensionChoice V))
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => I.cubeContribution ρ) :=
  bkar_formula_forestIndex_cube_contributions_with_choices
    (Classical.choice hchoices) ρ hρ

/--
Main scalar BKAR theorem — the forest interpolation formula: the value at the
all-ones configuration is the support-indexed sum of ordinary cube
contributions over abstract forest edge sets.
-/
theorem bkar_formula_forestIndex_cube_contributions
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ρ oneConfig =
      Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => I.cubeContribution ρ) :=
  bkar_formula_forestIndex_cube_contributions_of_nonempty_choices
    (Forest.nonempty_activeExtensionChoice V) ρ hρ

/--
Public scalar BKAR theorem with the empty forest sector split off explicitly
as `ρ zeroConfig`.
-/
theorem bkar_formula_nonempty
    (ρ : (Edge V → ℝ) → ℝ)
    (hρ : BKARContDiff ρ) :
    ∀ choices : Forest.ActiveExtensionChoice V,
      ρ oneConfig =
        ρ zeroConfig +
          Finset.sum
            ((Finset.univ : Finset (ForestIndex V)).filter
              (fun I => I.edges ≠ ∅))
            (fun I => Finset.sum (Forest.edgeSetOrders I.edges)
              (fun order =>
                Forest.boundarySupportOrderTreeFiber choices (Forest.empty V)
                  [] [] 1 I order ρ)) :=
  fun choices => bkar_formula_nonempty_with_choices choices ρ hρ

end BKAR
