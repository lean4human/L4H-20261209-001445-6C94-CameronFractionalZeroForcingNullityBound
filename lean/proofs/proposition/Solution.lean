import Target
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators Matrix

/-- The two copies of H share vertex 0. Their arms use consecutive a, p, b, c indices. -/
private def seedEdges : List (Fin 17 × Fin 17) :=
  [(1, 5), (9, 13),
   (1, 2), (1, 3), (3, 4), (0, 1), (0, 4),
   (5, 6), (5, 7), (7, 8), (0, 5), (0, 8),
   (9, 10), (9, 11), (11, 12), (0, 9), (0, 12),
   (13, 14), (13, 15), (15, 16), (0, 13), (0, 16)]

private def seedAdj (i j : Fin 17) : Prop :=
  i ≠ j ∧ (i, j) ∈ seedEdges ∨ j ≠ i ∧ (j, i) ∈ seedEdges

private instance seedAdjDecidable : DecidableRel seedAdj := fun i j => by
  unfold seedAdj
  infer_instance

private def seed : SimpleGraph (Fin 17) where
  Adj := seedAdj
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun i => by simp [seedAdj]⟩

private instance seedAdjInstance : DecidableRel seed.Adj := seedAdjDecidable

/-- The eight U and V forts of Proposition 3.7, and two occurrences of R. -/
private def seedFort : Fin 10 → Finset (Fin 17) :=
  ![{1, 4, 2, 6}, {5, 8, 6, 2}, {5, 8, 6, 3, 4}, {1, 4, 2, 7, 8},
    {9, 12, 10, 14}, {13, 16, 14, 10}, {13, 16, 14, 11, 12}, {9, 12, 10, 15, 16},
    {0, 3, 7, 11, 15}, {0, 3, 7, 11, 15}]

private theorem seedFort_nonempty : ∀ k, (seedFort k).Nonempty := by decide

private theorem seedFort_counts :
    ∀ (k : Fin 10) (v : Fin 17),
      v ∉ seedFort k → ((seedFort k).filter (seedAdj v)).card ≠ 1 := by decide

private theorem seedFort_isFort (k : Fin 10) : CameronQ61.IsFort seed (seedFort k) :=
  ⟨seedFort_nonempty k, seedFort_counts k⟩

private theorem seedFort_load :
    ∀ v : Fin 17, (Finset.univ.filter fun k => v ∈ seedFort k).card ≤ 3 := by decide

private theorem seedFractionalLower : (10 : ℝ) / 3 ≤ CameronQ61.fractionalZeroForcing seed := by
  unfold CameronQ61.fractionalZeroForcing
  apply le_csInf
  · refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, ?_⟩, rfl⟩
    intro F hF
    simpa using (Nat.one_le_cast (α := ℝ)).mpr (Finset.card_pos.mpr hF.1)
  · rintro _ ⟨w, hw, rfl⟩
    have hcover : (10 : ℝ) ≤ ∑ k, ∑ v ∈ seedFort k, w v := by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun (k : Fin 10) _ => hw.2 _ (seedFort_isFort k))
    have hsum : (∑ k, ∑ v ∈ seedFort k, w v) ≤ 3 * ∑ v, w v := by
      have inner (k : Fin 10) :
          (∑ v ∈ seedFort k, w v) = ∑ v, if v ∈ seedFort k then w v else 0 := by
        rw [← Finset.sum_filter]
        simp
      simp_rw [inner]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast seedFort_load v) (hw.1 v)
    linarith

/-- The left copy is transposed and its row and column order reversed.
    The right copy comes first. Each copy uses the pivot order for its p0 diagonal. -/
private def seedRows (leftZero rightZero : Bool) : Fin 14 → Fin 17 :=
  if rightZero then
    if leftZero then ![10, 11, 12, 14, 9, 13, 15, 8, 7, 2, 5, 0, 4, 1]
    else ![10, 11, 12, 14, 9, 13, 15, 4, 3, 2, 1, 0, 8, 5]
  else
    if leftZero then ![14, 15, 16, 13, 10, 9, 11, 8, 7, 2, 5, 0, 4, 1]
    else ![14, 15, 16, 13, 10, 9, 11, 4, 3, 2, 1, 0, 8, 5]

private def seedCols (leftZero rightZero : Bool) : Fin 14 → Fin 17 :=
  if rightZero then
    if leftZero then ![9, 12, 0, 13, 10, 15, 16, 7, 5, 1, 6, 4, 3, 2]
    else ![9, 12, 0, 13, 10, 15, 16, 3, 1, 2, 5, 8, 7, 6]
  else
    if leftZero then ![13, 16, 0, 9, 10, 11, 12, 7, 5, 1, 6, 4, 3, 2]
    else ![13, 16, 0, 9, 10, 11, 12, 3, 1, 2, 5, 8, 7, 6]

private theorem seedMinor_zeros :
    ∀ (l r : Bool) (i j : Fin 14), i < j →
      let u := seedRows l r i
      let v := seedCols l r j
      (u ≠ v ∧ ¬seedAdj u v) ∨ (u = 2 ∧ v = 2 ∧ l = true) ∨
        (u = 10 ∧ v = 10 ∧ r = true) := by decide

private theorem seedMinor_pivots :
    ∀ (l r : Bool) (i : Fin 14),
      let u := seedRows l r i
      let v := seedCols l r i
      (u ≠ v ∧ seedAdj u v) ∨ (u = 2 ∧ v = 2 ∧ l = false) ∨
        (u = 10 ∧ v = 10 ∧ r = false) := by decide

private theorem seedMinor_det_ne_zero {A : Matrix (Fin 17) (Fin 17) ℝ}
    (hA : A ∈ CameronQ61.SymGraphMatrices seed) (l r : Bool)
    (hl : l = true ↔ A 2 2 = 0) (hr : r = true ↔ A 10 10 = 0) :
    (A.submatrix (seedRows l r) (seedCols l r)).det ≠ 0 := by
  have hzero : (A.submatrix (seedRows l r) (seedCols l r)).IsLowerTriangular := by
    intro i j hij
    change A (seedRows l r i) (seedCols l r j) = 0
    rcases seedMinor_zeros l r i j hij with ⟨hne, hn⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
    · exact not_not.mp (mt ((hA.2 _ _ hne).mp) hn)
    · simpa only [hu, hv] using hl.mp h
    · simpa only [hu, hv] using hr.mp h
  rw [Matrix.det_of_isLowerTriangular _ hzero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change A (seedRows l r i) (seedCols l r i) ≠ 0
  rcases seedMinor_pivots l r i with ⟨hne, he⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
  · exact (hA.2 _ _ hne).mpr he
  · rw [hu, hv]
    intro he
    simpa [h] using hl.mpr he
  · rw [hu, hv]
    intro he
    simpa [h] using hr.mpr he

private theorem seedMaxNullityUpper : CameronQ61.maxSymNullity seed ≤ 3 := by
  classical
  unfold CameronQ61.maxSymNullity
  apply csSup_le'
  rintro _ ⟨A, hA, rfl⟩
  let l := decide (A 2 2 = 0)
  let r := decide (A 10 10 = 0)
  have hminor := seedMinor_det_ne_zero hA l r (by simp [l]) (by simp [r])
  have hrank := Matrix.rank_submatrix_le A (seedRows l r) (seedCols l r)
  rw [Matrix.rank_of_det_ne_zero hminor, Fintype.card_fin] at hrank
  have hdim : A.rank + CameronQ61.matrixNullity A = 17 := by
    simpa only [Matrix.rank, CameronQ61.matrixNullity, Module.finrank_pi,
      Fintype.card_fin] using A.mulVecLin.finrank_range_add_finrank_ker
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hbound := h (Fin 17) inferInstance inferInstance seed inferInstance
  have hnull : (CameronQ61.maxSymNullity seed : ℝ) ≤ 3 := by
    exact_mod_cast seedMaxNullityUpper
  linarith [seedFractionalLower]
