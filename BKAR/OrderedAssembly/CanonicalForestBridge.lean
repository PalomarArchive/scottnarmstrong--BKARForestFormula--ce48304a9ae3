import BKAR.OrderedAssembly.AllBranchesFiberBridge

/-! # Canonical forests realizing a support

For each forest index and each enumeration of its edge set, defines the
forest reached by following that order through a fixed active-extension
choice system (`reachedForestForSupportOrder`), and the canonical
representative `canonicalReachedForestForSupport` obtained from the
canonical order of the support.  Both carry the support as their edge set,
so every abstract forest index acquires a concrete forest realizing it.
-/

noncomputable section

namespace BKAR

namespace ForestIndex

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The canonical list order of a forest index, obtained from the finite edge-set
enumeration. This is a definite support representative; later sector sums may
still range over all permutations of the same support.
-/
def canonicalOrder (I : ForestIndex V) :
    {order : List (Edge V) // order ∈ Forest.edgeSetOrders I.edges} :=
  ⟨I.edges.toList,
    (Forest.mem_edgeSetOrders_iff I.edges).mpr (List.Perm.refl _)⟩

@[simp]
theorem canonicalOrder_val (I : ForestIndex V) :
    I.canonicalOrder.val = I.edges.toList :=
  rfl

end ForestIndex

namespace Forest

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The rich forest reached by following a canonical order of a forest index from
the empty forest through the selected active-extension choices.
-/
def reachedForestForSupportOrder
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V)
    (order : {order : List (Edge V) // order ∈ edgeSetOrders I.edges}) :
    Forest V :=
  Classical.choose
    (exists_followOrder?_eq_some_support_of_mem_edgeSetOrders
      choices order.property)

theorem followOrder?_reachedForestForSupportOrder
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V)
    (order : {order : List (Edge V) // order ∈ edgeSetOrders I.edges}) :
    followOrder? choices (Forest.empty V) order.val =
      some (reachedForestForSupportOrder choices I order) :=
  (Classical.choose_spec
    (exists_followOrder?_eq_some_support_of_mem_edgeSetOrders
      choices order.property)).1

theorem reachedForestForSupportOrder_support
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V)
    (order : {order : List (Edge V) // order ∈ edgeSetOrders I.edges}) :
    (reachedForestForSupportOrder choices I order).support = I :=
  (Classical.choose_spec
    (exists_followOrder?_eq_some_support_of_mem_edgeSetOrders
      choices order.property)).2

theorem reachedForestForSupportOrder_edges
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V)
    (order : {order : List (Edge V) // order ∈ edgeSetOrders I.edges}) :
    (reachedForestForSupportOrder choices I order).edges = I.edges := by
  rw [← Forest.support_edges (reachedForestForSupportOrder choices I order)]
  exact congr_arg ForestIndex.edges
    (reachedForestForSupportOrder_support choices I order)

theorem reachedForestForSupportOrder_order_mem_edgeOrders
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V)
    (order : {order : List (Edge V) // order ∈ edgeSetOrders I.edges}) :
    order.val ∈ (reachedForestForSupportOrder choices I order).edgeOrders := by
  rw [mem_edgeOrders_iff_toFinset_eq_and_nodup]
  constructor
  · rw [toFinset_eq_of_mem_edgeSetOrders order.property,
      reachedForestForSupportOrder_edges choices I order]
  · exact nodup_of_mem_edgeSetOrders order.property

/--
The rich forest reached through the canonical order of the support. This is a
fixed representative for the support once an active-extension choice system is
fixed.
-/
def canonicalReachedForestForSupport
    (choices : ActiveExtensionChoice V) (I : ForestIndex V) :
    Forest V :=
  reachedForestForSupportOrder choices I I.canonicalOrder

theorem canonicalReachedForestForSupport_support
    (choices : ActiveExtensionChoice V) (I : ForestIndex V) :
    (canonicalReachedForestForSupport choices I).support = I :=
  reachedForestForSupportOrder_support choices I I.canonicalOrder

theorem canonicalReachedForestForSupport_edges
    (choices : ActiveExtensionChoice V) (I : ForestIndex V) :
    (canonicalReachedForestForSupport choices I).edges = I.edges :=
  reachedForestForSupportOrder_edges choices I I.canonicalOrder

theorem canonicalReachedForestForSupport_order_mem_edgeOrders
    (choices : ActiveExtensionChoice V) (I : ForestIndex V)
    {order : List (Edge V)} (horder : order ∈ edgeSetOrders I.edges) :
    order ∈ (canonicalReachedForestForSupport choices I).edgeOrders := by
  rw [mem_edgeOrders_iff_toFinset_eq_and_nodup]
  constructor
  · rw [toFinset_eq_of_mem_edgeSetOrders horder,
      canonicalReachedForestForSupport_edges choices I]
  · exact nodup_of_mem_edgeSetOrders horder

theorem canonicalReachedForestForSupport_edgeOrders
    (choices : ActiveExtensionChoice V) (I : ForestIndex V) :
    (canonicalReachedForestForSupport choices I).edgeOrders =
      edgeSetOrders I.edges := by
  ext order
  rw [mem_edgeOrders_iff_toFinset_eq_and_nodup,
    mem_edgeSetOrders_iff_toFinset_eq_and_nodup,
    canonicalReachedForestForSupport_edges choices I]

/--
Canonical-rich bridge for one support/order sector: the root support fiber is
the ordered contribution of the rich forest reached by following that order.
-/
theorem rootBoundarySupportOrderContribution_eq_reachedForestForSupportOrder
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V)
    (order : {order : List (Edge V) // order ∈ edgeSetOrders I.edges})
    (ρ : (Edge V → ℝ) → ℝ) :
    rootBoundarySupportOrderContribution choices ρ I order.val =
      (reachedForestForSupportOrder choices I order).orderedContribution
        order.val ρ := by
  cases horderList : order.val with
  | nil =>
      have hI : I.edges = ∅ := by
        have hset : ([] : List (Edge V)).toFinset = I.edges := by
          simpa [horderList] using
            toFinset_eq_of_mem_edgeSetOrders order.property
        simpa using hset.symm
      have hreached :
          reachedForestForSupportOrder choices I order = Forest.empty V := by
        have hfollow :=
          followOrder?_reachedForestForSupportOrder choices I order
        simp [followOrder?, horderList] at hfollow
        exact hfollow.symm
      rw [hreached]
      exact rootBoundarySupportOrderContribution_empty_eq_orderedContribution_empty
        choices ρ I hI
  | cons e tail =>
      have hsupport :
          (reachedForestForSupportOrder choices I order).support = I :=
        reachedForestForSupportOrder_support choices I order
      have hroot :=
        rootBoundarySupportOrderContribution_eq_orderedContribution_of_followOrder_eq_some
          choices
          (followOrder?_reachedForestForSupportOrder choices I order)
          ρ
          (by
            rw [horderList]
            simp)
      simpa [horderList, hsupport] using hroot

theorem rootBoundarySupportOrderContribution_eq_reachedForestForSupportOrder_of_mem
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V) {order : List (Edge V)}
    (horder : order ∈ edgeSetOrders I.edges)
    (ρ : (Edge V → ℝ) → ℝ) :
    rootBoundarySupportOrderContribution choices ρ I order =
      (reachedForestForSupportOrder choices I ⟨order, horder⟩).orderedContribution
        order ρ :=
  rootBoundarySupportOrderContribution_eq_reachedForestForSupportOrder
    choices I ⟨order, horder⟩ ρ

theorem sum_rootBoundarySupportOrderContribution_eq_sum_reachedForestForSupportOrder
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) :
    Finset.sum (edgeSetOrders I.edges)
        (fun order =>
          rootBoundarySupportOrderContribution choices ρ I order) =
      Finset.sum (edgeSetOrders I.edges).attach
        (fun order =>
          (reachedForestForSupportOrder choices I order).orderedContribution
            order.val ρ) := by
  rw [← (edgeSetOrders I.edges).sum_attach
    (fun order => rootBoundarySupportOrderContribution choices ρ I order)]
  apply Finset.sum_congr rfl
  intro order _
  exact
    rootBoundarySupportOrderContribution_eq_reachedForestForSupportOrder
      choices I order ρ

end Forest

end BKAR
