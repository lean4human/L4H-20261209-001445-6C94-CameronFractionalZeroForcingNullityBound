import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Ring.Real

open scoped BigOperators Matrix

/-- A nonempty vertex set that no outside vertex meets in exactly one neighbor. -/
def CameronQ61.IsFort {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ v ∉ F, (F.filter (G.Adj v)).card ≠ 1

/-- Nonnegative weights covering every fort. Every fort contains a minimal fort. -/
def CameronQ61.FeasibleWeight {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ F, CameronQ61.IsFort G F → 1 ≤ ∑ v ∈ F, w v

/-- The fractional zero forcing number, as the infimum of feasible costs. -/
noncomputable def CameronQ61.fractionalZeroForcing {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf {z | ∃ w : V → ℝ, CameronQ61.FeasibleWeight G w ∧ z = ∑ v, w v}

/-- Real symmetric matrices with exact off-diagonal edge support and arbitrary diagonal. -/
def CameronQ61.SymGraphMatrices {V : Type} (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {A | A.IsSymm ∧ ∀ u v : V, u ≠ v → (A u v ≠ 0 ↔ G.Adj u v)}

/-- Real dimension of the right kernel of a matrix. -/
noncomputable def CameronQ61.matrixNullity {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker A.mulVecLin)

/-- The maximum of the attainable nullities, which are bounded by the order. -/
noncomputable def CameronQ61.maxSymNullity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sSup (CameronQ61.matrixNullity '' CameronQ61.SymGraphMatrices G)

/-- Cameron, Hogben, Kenter, Mojallal and Schuerger, Question 6.1, second inequality. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      CameronQ61.fractionalZeroForcing G ≤ (CameronQ61.maxSymNullity G : ℝ)
