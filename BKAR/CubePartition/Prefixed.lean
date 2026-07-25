import BKAR.CubePartition.Branches

section TypeclassCache

variable (V : Type*) [Fintype V] [DecidableEq V]

private instance : Fintype V := inferInstance
private instance : DecidableEq V := inferInstance

end TypeclassCache

noncomputable section

namespace BKAR

namespace Forest

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace ActiveTerminalBranchData

variable {F : Forest V}

/--
At a general recursion node, the selected terminal branch sum is a finite sum
of ordered simplices whose edge order is the accumulated prefix followed by
the selected terminal growth order.
-/
theorem branchIntegralAux_mixedPartialList_eq_sum_prefixed_orderedSimplexIntegralAux
    (data : ActiveTerminalBranchData F)
    (pref : List (Edge V)) (prefixTs : List ℝ)
    (hpref : pref.toFinset = F.edges)
    (hprefixTs : prefixTs.length = pref.length)
    (top : ℝ) (ρ : (Edge V → ℝ) → ℝ) :
    data.branchIntegralAux top (F.paramsOfOrder pref prefixTs)
        (mixedPartialList pref.reverse ρ) =
      Finset.sum F.activeEdges.attach
        (fun e => orderedSimplexIntegralAux top (data.growth e).order
          (fun ts => mixedPartialList (pref ++ (data.growth e).order).reverse ρ
            ((data.growth e).terminal.standardInterp
              ((data.growth e).terminal.paramsOfOrder
                (pref ++ (data.growth e).order) (prefixTs ++ ts))))) := by
  rw [data.branchIntegralAux_eq_sum_growth_branchIntegralAux]
  apply Finset.sum_congr rfl
  intro e _
  exact (data.growth e).branchIntegralAux_mixedPartialList_eq_orderedSimplexIntegralAux_paramsOfOrder_append
    pref prefixTs hpref hprefixTs top ρ

end ActiveTerminalBranchData

end Forest

end BKAR
