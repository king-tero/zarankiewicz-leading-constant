import Zara.Ordinary

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Zara

private lemma weighted_columns {V : Type} [Fintype V] (G : SimpleGraph V)
    (u : V → ℝ) (E : Finset V) :
    (∑ i ∈ E, ∑ j ∈ G.neighborFinset i, u j) =
      ∑ j, ((E.filter fun i => j ∈ G.neighborFinset i).card : ℝ)*u j := by
  have hrow (i : V) : (∑ j ∈ G.neighborFinset i, u j) =
      ∑ j, if j ∈ G.neighborFinset i then u j else 0 := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp

theorem max_weight {V : Type} [Fintype V] (G : SimpleGraph V)
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (h1 : ∑ i, u i=1)
    {r : ℝ} (hr : 0 < r)
    (he : ∀ i, r*u i ≤ ∑ j ∈ G.neighborFinset i, u j) :
    ∀ i, u i ≤ 1/r := by
  intro i
  have hn : (∑ j ∈ G.neighborFinset i, u j) ≤ ∑ j, u j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hu j)
  have hh : r*u i ≤ 1 := (he i).trans (hn.trans_eq h1)
  apply (le_div_iff₀ hr).mpr
  nlinarith

theorem total_weight {V : Type} [Fintype V] (G : SimpleGraph V)
    (u : V → ℝ) (_hu : ∀ i, 0 ≤ u i) (h1 : ∑ i, u i=1)
    {r : ℝ} (_hr : 0 < r)
    (he : ∀ i, r*u i ≤ ∑ j ∈ G.neighborFinset i, u j) :
    r ≤ ∑ i, ((G.neighborFinset i).card : ℝ)*u i := by
  have hsum := Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset V)) => he i)
  rw [← Finset.mul_sum, h1, mul_one, weighted_columns G u Finset.univ] at hsum
  have hfilter (j : V) : (Finset.univ.filter fun i => j ∈ G.neighborFinset i) =
      G.neighborFinset j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset, G.adj_comm]
  simpa only [hfilter] using hsum

theorem small_weight {V : Type} [Fintype V] (G : SimpleGraph V)
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (h1 : ∑ i, u i=1)
    {r : ℝ} (hr : 0 < r)
    (he : ∀ i, r*u i ≤ ∑ j ∈ G.neighborFinset i, u j)
    (E B : Finset V) {D : ℝ} (hD : 0 ≤ D)
    (hLow : ∀ j, j ∉ B →
      ((E.filter fun i => j ∈ G.neighborFinset i).card : ℝ) ≤ D) :
    r*(∑ i ∈ E, u i) ≤ D+(B.card : ℝ)*(E.card : ℝ)/r := by
  have hmax := max_weight G u hu h1 hr he
  have hsum := Finset.sum_le_sum (fun i (_hi : i ∈ E) => he i)
  rw [← Finset.mul_sum, weighted_columns G u E] at hsum
  have hpoint (j : V) :
      ((E.filter fun i => j ∈ G.neighborFinset i).card : ℝ)*u j ≤
      D*u j+(if j ∈ B then (E.card : ℝ)/r else 0) := by
    by_cases hj : j ∈ B
    · have hcount : ((E.filter fun i => j ∈ G.neighborFinset i).card : ℝ) ≤ E.card := by
        exact_mod_cast Finset.card_filter_le E (fun i => j ∈ G.neighborFinset i)
      have hmul := mul_le_mul_of_nonneg_right hcount (hu j)
      have hmul' : (E.card : ℝ)*u j ≤ (E.card : ℝ)/r := by
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left (hmax j) (show (0 : ℝ) ≤ E.card by positivity)
      have hDu := mul_nonneg hD (hu j)
      simp only [hj, ↓reduceIte]
      nlinarith
    · simpa only [hj, ↓reduceIte, add_zero] using
        mul_le_mul_of_nonneg_right (hLow j hj) (hu j)
  have hupper := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => hpoint j)
  have heq : (∑ j, (D*u j+(if j ∈ B then (E.card : ℝ)/r else 0))) =
      D+(B.card : ℝ)*(E.card : ℝ)/r := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_one,
      Finset.sum_ite_mem, Finset.univ_inter]
    simp [mul_div_assoc]
  exact hsum.trans (hupper.trans_eq heq)

end Zara
