import Zara.Profile
import Zara.Weights

/-! Degree tails for the spectral estimate. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

variable {V : Type} [Fintype V]

lemma restrict_free {t s : ℕ} (G : SimpleGraph V)
    (hf : ¬ (completeBipartiteGraph (Fin t) (Fin s)).IsContained G) (E B : Finset V) :
    avoids E B (fun i => G.neighborFinset i) t s := by
  intro A hA
  have h : A ∈ (univ : Finset V).powersetCard t :=
    mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hA).2⟩
  refine lt_of_le_of_lt (card_le_card ?_) (avoids_of_free G t s hf A h)
  intro j hj
  simp only [support, mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.2

lemma tail_mass {t s : ℕ} (G : SimpleGraph V) (ht : 4 ≤ t) (hs : 2 ≤ s)
    (hf : ¬ (completeBipartiteGraph (Fin t) (Fin s)).IsContained G)
    {c D N : ℝ} (hc : 0 < c) (hN : 0 < N) (hn : (Fintype.card V : ℝ) = N^t)
    (hd : D = N^(t-1)) (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (h1 : ∑ i, u i = 1)
    {r : ℝ} (hr : 0 < r) (he : ∀ i, r*u i ≤ ∑ j ∈ G.neighborFinset i, u j)
    (E : Finset V) (hE : ∀ i, i ∉ E → ((G.neighborFinset i).card:ℝ) ≤ c*D) :
    r^2 ≤ c*D*r + 2*(s:ℝ)*D*(r*∑ i ∈ E, u i) + 2*(t:ℝ)*N^t := by
  let d := fun i => ((G.neighborFinset i).card:ℝ)
  let H := univ.filter (fun i => 2*(s:ℝ)*D ≤ d i)
  have hD : 0 < D := by rw [hd]; positivity
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hmax := max_weight G u hu h1 hr he
  have hsum : (∑ i ∈ H, d i) ≤ 2*(t:ℝ)*N^t := by
    have hm := high_rows ht (by omega : 1 ≤ s) H (univ : Finset V)
      (fun i => G.neighborFinset i) (restrict_free G hf H univ)
      (fun _ _ => subset_univ _) hN (by simpa using hn)
      (by intro i hi; rw [← hd]; exact (mem_filter.mp hi).2)
    simpa [mass, d, hn] using hm
  have hp (i : V) :
      d i * u i * r ≤ c*D*r*u i + (if i ∈ E then 2*(s:ℝ)*D*r*u i else 0)
        + (if i ∈ H then d i else 0) := by
    have hd0 : 0 ≤ d i := Nat.cast_nonneg _
    have ha : 0 ≤ c*D*r*u i := mul_nonneg (by positivity) (hu i)
    have hb : 0 ≤ if i ∈ E then 2*(s:ℝ)*D*r*u i else 0 := by
      split
      · exact mul_nonneg (by positivity) (hu i)
      · exact le_rfl
    by_cases h : i ∈ H
    · rw [ite_eq_left h]
      have hm := (le_div_iff₀ hr).mp (hmax i)
      nlinarith [mul_le_mul_of_nonneg_left hm hd0]
    rw [ite_eq_right h]
    have hi : d i < 2*(s:ℝ)*D := lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩))
    by_cases he' : i ∈ E
    · rw [ite_eq_left he']
      nlinarith [mul_le_mul_of_nonneg_right hi.le (mul_nonneg (hu i) hr.le)]
    · rw [ite_eq_right he']
      have hij : d i ≤ c*D := hE i he'
      nlinarith [mul_le_mul_of_nonneg_right hij (mul_nonneg (hu i) hr.le)]
  have h := sum_le_sum fun i (_hi : i ∈ (univ : Finset V)) => hp i
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, h1, mul_one,
      sum_ite_mem, univ_inter, ← mul_sum, sum_ite_mem, univ_inter] at h
  have htot : r ≤ ∑ i, d i * u i := total_weight G u hu h1 hr he
  nlinarith [mul_le_mul_of_nonneg_right htot hr.le]

lemma tail_weight {t s : ℕ} (G : SimpleGraph V) (ht : 4 ≤ t) (hs : 2 ≤ s)
    (hf : ¬ (completeBipartiteGraph (Fin t) (Fin s)).IsContained G)
    {D K δ C : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hC : 0 < C)
    (htD : (t:ℝ) ≤ δ*D) (hK : 1 ≤ K)
    (hKD : (s:ℝ)*(K/δ)^t*K ≤ δ*C*D)
    (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) (h1 : ∑ i, u i = 1)
    {r : ℝ} (hr : C*D < r) (he : ∀ i, r*u i ≤ ∑ j ∈ G.neighborFinset i, u j)
    (E : Finset V) (hE : (E.card:ℝ) ≤ K*D) :
    r*(∑ i ∈ E, u i) ≤ 3*δ*D := by
  let d := fun j => ((E.filter (fun i => j ∈ G.neighborFinset i)).card:ℝ)
  let B := univ.filter fun j => 2*δ*D < d j
  have hr0 := (mul_pos hC hD).trans hr
  have hk := zero_lt_one.trans_le hK
  have hb := dense_tail ht (by omega : 1 ≤ s) E B (fun i => G.neighborFinset i)
    (restrict_free G hf E B) (mul_pos hδ hD)
    (by intro j hj; change δ*D+(t:ℝ) ≤ d j; linarith [(mem_filter.mp hj).2])
  have hb' : (B.card:ℝ) ≤ (s:ℝ)*(K/δ)^t := by
    apply (mul_le_mul_iff_left₀ (pow_pos (mul_pos hδ hD) t)).mp
    rw [mul_assoc, ← mul_pow, show K/δ*(δ*D) = K*D by field_simp]
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hE _)
      (Nat.cast_nonneg _))
  have hb'' : (B.card:ℝ)*(E.card:ℝ)/r ≤ δ*D := by
    rw [div_le_iff₀ hr0]
    calc
      _ ≤ (s:ℝ)*(K/δ)^t*(K*D) :=
        mul_le_mul hb' hE (Nat.cast_nonneg _) (by positivity)
      _ = (s:ℝ)*(K/δ)^t*K*D := by ring
      _ ≤ δ*C*D*D := mul_le_mul_of_nonneg_right hKD hD.le
      _ = δ*D*(C*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr.le (by positivity)
  have hw := small_weight G u hu h1 hr0 he E B (show 0 ≤ 2*δ*D by positivity)
    (by intro j hj; exact le_of_not_gt (fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)))
  linarith

end Zara
