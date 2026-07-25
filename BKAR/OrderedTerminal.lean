import BKAR.OrderedBranch

section TypeclassCache

variable (V : Type*) [Fintype V] [DecidableEq V]

private instance : Fintype V := inferInstance
private instance : DecidableEq V := inferInstance

end TypeclassCache

noncomputable section

namespace BKAR

namespace Forest

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace ActiveExtension

variable {F : Forest V} {e : Edge V}

/--
The one-edge ordered growth determined by a chosen active extension.
-/
def singletonGrowth (h : ActiveExtension F e) :
    OrderedGrowth F [e] h.forest :=
  OrderedGrowth.cons h.extension (OrderedGrowth.nil h.forest)

theorem singletonGrowth_firstStep (h : ActiveExtension F e) :
    h.singletonGrowth.firstStep = h.extension :=
  rfl

theorem singletonGrowth_tailGrowth (h : ActiveExtension F e) :
    h.singletonGrowth.tailGrowth = OrderedGrowth.nil h.forest :=
  rfl

theorem singletonGrowth_branchIntegralAux_eq_integral_partialDeriv_twoParamInterp_of_activeEdges_eq_empty
    (h : ActiveExtension F e) (top : ℝ) (u : F.EdgeParam → ℝ)
    (ρ : (Edge V → ℝ) → ℝ) (hterm : h.forest.activeEdges = ∅) :
    h.singletonGrowth.branchIntegralAux top u ρ =
      ∫ t in 0..top, partialDeriv e ρ
        (h.forest.twoParamInterp (h.extension.extendParam u t) t) := by
  rw [singletonGrowth, OrderedGrowth.branchIntegralAux_cons_nil_eq_integral_partialDeriv_standardInterp]
  apply intervalIntegral.integral_congr
  intro t _
  change partialDeriv e ρ
      (h.forest.standardInterp (h.extension.extendParam u t)) =
    partialDeriv e ρ
      (h.forest.twoParamInterp (h.extension.extendParam u t) t)
  rw [← h.forest.twoParamInterp_eq_standardInterp_of_activeEdges_eq_empty
    (h.extension.extendParam u t) t hterm]

theorem integral_partialDeriv_twoParamInterp_eq_singletonGrowth_branchIntegralAux_of_activeEdges_eq_empty
    (h : ActiveExtension F e) (top : ℝ) (u : F.EdgeParam → ℝ)
    (ρ : (Edge V → ℝ) → ℝ) (hterm : h.forest.activeEdges = ∅) :
    (∫ t in 0..top, partialDeriv e ρ
        (h.forest.twoParamInterp (h.extension.extendParam u t) t)) =
      h.singletonGrowth.branchIntegralAux top u ρ :=
  (h.singletonGrowth_branchIntegralAux_eq_integral_partialDeriv_twoParamInterp_of_activeEdges_eq_empty
    top u ρ hterm).symm

theorem singletonGrowth_branchIntegral_eq_integral_partialDeriv_twoParamInterp_of_activeEdges_eq_empty
    (h : ActiveExtension F e) (u : F.EdgeParam → ℝ)
    (ρ : (Edge V → ℝ) → ℝ) (hterm : h.forest.activeEdges = ∅) :
    h.singletonGrowth.branchIntegral u ρ =
      ∫ t in 0..(1 : ℝ), partialDeriv e ρ
        (h.forest.twoParamInterp (h.extension.extendParam u t) t) :=
  h.singletonGrowth_branchIntegralAux_eq_integral_partialDeriv_twoParamInterp_of_activeEdges_eq_empty
    1 u ρ hterm

theorem integral_partialDeriv_twoParamInterp_eq_singletonGrowth_branchIntegral_of_activeEdges_eq_empty
    (h : ActiveExtension F e) (u : F.EdgeParam → ℝ)
    (ρ : (Edge V → ℝ) → ℝ) (hterm : h.forest.activeEdges = ∅) :
    (∫ t in 0..(1 : ℝ), partialDeriv e ρ
        (h.forest.twoParamInterp (h.extension.extendParam u t) t)) =
      h.singletonGrowth.branchIntegral u ρ :=
  (h.singletonGrowth_branchIntegral_eq_integral_partialDeriv_twoParamInterp_of_activeEdges_eq_empty
    u ρ hterm).symm

end ActiveExtension

end Forest

end BKAR
