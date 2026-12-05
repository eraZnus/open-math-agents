import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R2.H2: hypothesis H2 of reduction
-- Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R2
-- Credit: @eraZnus
-- No five points of T are collinear, so every line contains at most four points of Q. Greedy:
-- pick p ∈ Q, discard the points on line(v, p) or line(w, p) (at most 8 points, p included), and
-- recurse; the chosen points have pairwise distinct lines through v and through w, and
-- |Q| ≤ 8 |R|.

open EuclideanGeometry
open scoped Classical

namespace OMAStepErdos101H2

lemma collinear_of_subset_line {S : Set ℝ²} {a b : ℝ²} (h : S ⊆ line[ℝ, a, b]) :
    Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h hp)
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma card_on_line_le {T Q : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²)) (hQ : Q ⊆ T)
    (a b : ℝ²) : (Q.filter (fun q => q ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  push_neg at h
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (Q.filter
    (fun q => q ∈ line[ℝ, a, b])).card by omega)
  apply hT (A : Set ℝ²)
  · intro x hx
    exact hQ (Finset.mem_filter.mp (hA hx)).1
  · exact A.finite_toSet
  · rw [Set.ncard_coe_finset, hcard]
  · exact collinear_of_subset_line (fun x hx => (Finset.mem_filter.mp (hA hx)).2)

end OMAStepErdos101H2

open OMAStepErdos101H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H2 := by
  intro T Q v w hT hQ
  induction Q using Finset.strongInduction with
  | H Q ih =>
    rcases Q.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · set Q' := Q.filter (fun q => line[ℝ, v, q] ≠ line[ℝ, v, p] ∧ line[ℝ, w, q] ≠ line[ℝ, w, p])
        with hQ'def
      have hsub : Q' ⊂ Q := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have hpQ' : p ∈ Q' := h ▸ hp
        exact (Finset.mem_filter.mp hpQ').2.1 rfl
      obtain ⟨R', hR'Q, hR'prop, hR'card⟩ := ih Q' hsub ((Finset.filter_subset _ _).trans hQ)
      have hpR' : p ∉ R' := fun h => (Finset.mem_filter.mp (hR'Q h)).2.1 rfl
      have hc : (insert p R').card = R'.card + 1 := by
        first
        | exact Finset.card_insert_of_not_mem hpR'
        | exact Finset.card_insert_of_notMem hpR'
      refine ⟨insert p R', Finset.insert_subset hp (hR'Q.trans (Finset.filter_subset _ _)), ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · have hbq := (Finset.mem_filter.mp (hR'Q hb')).2
            exact ⟨fun h => hbq.1 h.symm, fun h => hbq.2 h.symm⟩
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · have haq := (Finset.mem_filter.mp (hR'Q ha')).2
            exact ⟨haq.1, haq.2⟩
          · exact hR'prop a ha' b hb' hab
      · have hrem : Q.card ≤ Q'.card + (Q.filter (fun q => q ∈ line[ℝ, v, p])).card +
            (Q.filter (fun q => q ∈ line[ℝ, w, p])).card := by
          have hU : Q ⊆ Q' ∪ Q.filter (fun q => q ∈ line[ℝ, v, p]) ∪
              Q.filter (fun q => q ∈ line[ℝ, w, p]) := by
            intro q hq
            by_cases hq' : q ∈ Q'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq')
            · have hq'' : ¬ (line[ℝ, v, q] ≠ line[ℝ, v, p] ∧ line[ℝ, w, q] ≠ line[ℝ, w, p]) :=
                fun h => hq' (Finset.mem_filter.mpr ⟨hq, h⟩)
              rw [not_and_or, not_not, not_not] at hq''
              rcases hq'' with h | h
              · apply Finset.mem_union_left
                apply Finset.mem_union_right
                exact Finset.mem_filter.mpr ⟨hq, h ▸ right_mem_affineSpan_pair ℝ v q⟩
              · apply Finset.mem_union_right
                exact Finset.mem_filter.mpr ⟨hq, h ▸ right_mem_affineSpan_pair ℝ w q⟩
          have h1 := Finset.card_le_card hU
          have h2 := Finset.card_union_le (Q' ∪ Q.filter (fun q => q ∈ line[ℝ, v, p]))
            (Q.filter (fun q => q ∈ line[ℝ, w, p]))
          have h3 := Finset.card_union_le Q' (Q.filter (fun q => q ∈ line[ℝ, v, p]))
          omega
        have h1 := card_on_line_le hT hQ v p
        have h2 := card_on_line_le hT hQ w p
        rw [hc]
        omega
