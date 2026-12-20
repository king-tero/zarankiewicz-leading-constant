import Zara.Leading
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Zara

/-- The ordinary, non-induced complete-bipartite-free leading edge bound. -/
def Ordinary (t s : ℕ) (lam : ℝ) : Prop :=
  ∀ C : ℝ, lam ^ (t : ℝ)⁻¹ < C →
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V →
      ¬ (completeBipartiteGraph (Fin t) (Fin s)).IsContained G →
      (G.edgeFinset.card : ℝ) ≤
        (C/2)*(Fintype.card V : ℝ)^(2-(t : ℝ)⁻¹)

lemma avoids_of_free {V : Type} [Fintype V] (G : SimpleGraph V)
    (t s : ℕ)
    (hfree : ¬ (completeBipartiteGraph (Fin t) (Fin s)).IsContained G) :
    avoids Finset.univ Finset.univ (fun v => G.neighborFinset v) t s := by
  intro A hA
  have hAt : A.card=t := (Finset.mem_powersetCard.mp hA).2
  by_contra hsmall
  have hcard : s ≤ (support Finset.univ (fun v => G.neighborFinset v) A).card :=
    Nat.le_of_not_gt hsmall
  obtain ⟨R, hR, hRs⟩ := Finset.exists_subset_card_eq hcard
  apply hfree
  apply SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
  refine ⟨A, R, ?_, ?_, ?_⟩
  · simpa using hAt
  · simpa using hRs
  · intro a ha b hb
    have hbs := hR hb
    have hball : ∀ i ∈ A, b ∈ G.neighborFinset i := by
      simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using hbs
    simpa using hball a ha

private lemma graph_mass {V : Type} [Fintype V] (G : SimpleGraph V) :
    mass Finset.univ (fun v => G.neighborFinset v)=2*(G.edgeFinset.card : ℝ) := by
  unfold mass
  simp_rw [G.card_neighborFinset_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem ordinary_of_leading {t s : ℕ} {lam : ℝ}
    (ht : 4 ≤ t) (h : Leading t s lam) : Ordinary t s lam := by
  intro C hC
  obtain ⟨K, hK, hlead⟩ := h C hC
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (K^t)
  refine ⟨n₀, ?_⟩
  intro V _ G hn hfree
  let n : ℝ := Fintype.card V
  have ht0 : t ≠ 0 := by omega
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKn : K^t ≤ n := by
    have hh : (n₀ : ℝ) ≤ n := by
      change (n₀ : ℝ) ≤ (Fintype.card V : ℝ)
      exact_mod_cast hn
    exact hn₀.le.trans hh
  have hnpos : 0 < n := lt_of_lt_of_le (pow_pos hKpos _) hKn
  have hroot : (n^((t : ℝ)⁻¹))^t=n := Real.rpow_inv_natCast_pow hnpos.le ht0
  have hKr : K ≤ n^((t : ℝ)⁻¹) := by
    apply (pow_le_pow_iff_left₀ hKpos.le (Real.rpow_nonneg hnpos.le _) ht0).mp
    rwa [hroot]
  have hprod : n^((t : ℝ)⁻¹)*n^(1-(t : ℝ)⁻¹)=n := by
    rw [← Real.rpow_add hnpos,
      show (t : ℝ)⁻¹+(1-(t : ℝ)⁻¹)=(1 : ℝ) by ring, Real.rpow_one]
  have hshape : K*n^(1-(t : ℝ)⁻¹) ≤ n := by
    calc
      _ ≤ n^((t : ℝ)⁻¹)*n^(1-(t : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hKr (Real.rpow_nonneg hnpos.le _)
      _ = n := hprod
  have hi : inside (Finset.univ : Finset V) Finset.univ (fun v => G.neighborFinset v) := by
    intro i _
    exact Finset.subset_univ _
  have hh := hlead (Finset.univ : Finset V) Finset.univ (fun v => G.neighborFinset v)
    (by simpa [n] using hKn) (by simpa [n] using hshape) hi (avoids_of_free G t s hfree)
  rw [graph_mass] at hh
  have hpower : n*n^(1-(t : ℝ)⁻¹)=n^(2-(t : ℝ)⁻¹) := by
    rw [show (2 : ℝ)-(t : ℝ)⁻¹=1+(1-(t : ℝ)⁻¹) by ring,
      Real.rpow_add hnpos, Real.rpow_one]
  change (G.edgeFinset.card : ℝ) ≤ (C/2)*n^(2-(t : ℝ)⁻¹)
  have hh' : 2*(G.edgeFinset.card : ℝ) ≤ C*n^(2-(t : ℝ)⁻¹) := by
    simpa [n, ← mul_assoc, ← hpower] using hh
  linarith

end Zara
