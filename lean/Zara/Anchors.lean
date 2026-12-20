import Zara.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

lemma choose_step (d k : ℕ) :
    ((k+1 : ℕ) : ℝ) * (d.choose (k+1) : ℝ) =
      ((d : ℝ) - k) * (d.choose k : ℝ) := by
  by_cases h : k ≤ d
  · have hh := Nat.choose_succ_right_eq d k
    have hh' : (d.choose (k+1) : ℝ) * (k+1 : ℕ) =
        (d.choose k : ℝ) * ((d : ℝ)-k) := by
      exact_mod_cast hh
    nlinarith
  · have hd : d < k := Nat.lt_of_not_ge h
    simp [Nat.choose_eq_zero_of_lt hd,
      Nat.choose_eq_zero_of_lt (lt_trans hd (Nat.lt_succ_self k))]

lemma choose_covariance {α : Type} (U : Finset α) (d : α → ℕ) (k : ℕ) :
    (∑ x ∈ U, (d x : ℝ)) * (∑ x ∈ U, ((d x).choose k : ℝ)) ≤
      (U.card : ℝ) * ∑ x ∈ U, (d x : ℝ) * ((d x).choose k : ℝ) := by
  have hh : MonovaryOn (fun x => ((d x).choose k : ℝ))
      (fun x => (d x : ℝ)) (U : Set α) := by
    intro i _ j _ hij
    change (d i : ℝ) < d j at hij
    change ((d i).choose k : ℝ) ≤ (d j).choose k
    exact_mod_cast Nat.choose_mono k (le_of_lt (show d i < d j by exact_mod_cast hij))
  simpa [mul_comm] using hh.sum_mul_sum_le_card_mul_sum

lemma choose_moment {α : Type} (U : Finset α) (d : α → ℕ) (r : ℕ)
    (D : ℝ) (hD : 0 ≤ D) (hU : 0 < U.card)
    (havg : (U.card : ℝ) * (D+r) ≤ ∑ x ∈ U, (d x : ℝ)) :
    (U.card : ℝ) * D^r ≤ (r.factorial : ℝ) * ∑ x ∈ U, ((d x).choose r : ℝ) := by
  have hu : (0 : ℝ) < U.card := by exact_mod_cast hU
  have step (k : ℕ) (hk : k ≤ r) :
      D * (∑ x ∈ U, ((d x).choose k : ℝ)) ≤
        ((k+1 : ℕ) : ℝ) * ∑ x ∈ U, ((d x).choose (k+1) : ℝ) := by
    have cov := choose_covariance U d k
    have sn : 0 ≤ ∑ x ∈ U, ((d x).choose k : ℝ) := by positivity
    have hc := mul_le_mul_of_nonneg_right havg sn
    have hr : (k : ℝ) ≤ r := by exact_mod_cast hk
    have hs : (∑ x ∈ U, (d x : ℝ) * ((d x).choose k : ℝ)) =
        ((k+1 : ℕ) : ℝ) * (∑ x ∈ U, ((d x).choose (k+1) : ℝ)) +
          (k : ℝ) * ∑ x ∈ U, ((d x).choose k : ℝ) := by
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      have hx := choose_step (d x) k
      nlinarith
    rw [hs] at cov
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) sn]
  have aux (k : ℕ) (hk : k ≤ r) :
      (U.card : ℝ) * D^k ≤ (k.factorial : ℝ) * ∑ x ∈ U, ((d x).choose k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      have st := step k (Nat.le_of_succ_le hk)
      have hh := mul_le_mul_of_nonneg_left st (show (0 : ℝ) ≤ k.factorial by positivity)
      have hh' := mul_le_mul_of_nonneg_right ih' hD
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      nlinarith
  exact aux r le_rfl

lemma card_indicator {α : Type} (U S : Finset α) (hs : S ⊆ U) :
    (S.card : ℝ) = ∑ x ∈ U, if x ∈ S then (1 : ℝ) else 0 := by
  classical
  rw [← sum_filter]
  have he : U.filter (fun x => x ∈ S) = S := by ext x; simp; exact fun h => hs h
  rw [he]
  simp

lemma mass_columns {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α)
    (h : inside I U B) :
    mass I B = ∑ x ∈ U, ((I.filter (fun i => x ∈ B i)).card : ℝ) := by
  classical
  unfold mass
  calc
    _ = ∑ i ∈ I, ∑ x ∈ U, if x ∈ B i then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      exact card_indicator U (B i) (h i hi)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp

lemma anchor_filter {ι α : Type} (I : Finset ι) (U : Finset α)
    (B : ι → Finset α) (r : ℕ) (x : α) (hx : x ∈ U) :
    (I.powersetCard r).filter (fun A => x ∈ support U B A) =
      (I.filter (fun i => x ∈ B i)).powersetCard r := by
  classical
  ext A
  simp only [mem_filter, mem_powersetCard, support, hx, true_and]
  constructor
  · rintro ⟨⟨hA, hc⟩, hall⟩
    exact ⟨fun i hi => mem_filter.mpr ⟨hA hi, hall i hi⟩, hc⟩
  · rintro ⟨hA, hc⟩
    exact ⟨⟨fun i hi => (mem_filter.mp (hA hi)).1, hc⟩,
      fun i hi => (mem_filter.mp (hA hi)).2⟩

lemma sum_support {ι α : Type} (I : Finset ι) (U : Finset α)
    (B : ι → Finset α) (r : ℕ) :
    (∑ A ∈ I.powersetCard r, ((support U B A).card : ℝ)) =
      ∑ x ∈ U, ((I.filter (fun i => x ∈ B i)).card.choose r : ℝ) := by
  classical
  calc
    _ = ∑ A ∈ I.powersetCard r, ∑ x ∈ U,
        if x ∈ support U B A then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro A _
      exact card_indicator U _ (filter_subset _ _)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter, anchor_filter I U B r x hx]
      simp

lemma remnant_columns {ι α : Type} (I : Finset ι) (U : Finset α)
    (B : ι → Finset α) (r : ℕ) (A : Finset ι) (hA : A ∈ I.powersetCard r) :
    mass (I \ A) (fun i => B i ∩ support U B A) =
      ∑ x ∈ U, if x ∈ support U B A then
        ((I.filter (fun i => x ∈ B i)).card : ℝ) - r else 0 := by
  classical
  rw [mass_columns (I \ A) U (fun i => B i ∩ support U B A)
    (fun i _ => (inter_subset_right.trans (filter_subset _ _)))]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ support U B A
  · rw [ite_eq_left hx]
    have hsub : A ⊆ I.filter (fun i => x ∈ B i) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_powersetCard.mp hA).1 hi,
        (mem_filter.mp hx).2 i hi⟩
    have he : (I \ A).filter (fun i => x ∈ B i ∩ support U B A) =
        (I.filter (fun i => x ∈ B i)) \ A := by
      ext i
      simp [hx, and_assoc, and_comm, and_left_comm]
    rw [he, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
      (mem_powersetCard.mp hA).2]
  · rw [ite_eq_right hx]
    simp [hx]

lemma sum_remnant {ι α : Type} (I : Finset ι) (U : Finset α)
    (B : ι → Finset α) (r : ℕ) :
    (∑ A ∈ I.powersetCard r, mass (I \ A) (fun i => B i ∩ support U B A)) =
      ∑ x ∈ U, (((I.filter (fun i => x ∈ B i)).card : ℝ) - r) *
        ((I.filter (fun i => x ∈ B i)).card.choose r : ℝ) := by
  classical
  calc
    _ = ∑ A ∈ I.powersetCard r, ∑ x ∈ U,
        if x ∈ support U B A then
          ((I.filter (fun i => x ∈ B i)).card : ℝ) - r else 0 := by
      apply sum_congr rfl
      intro A hA
      exact remnant_columns I U B r A hA
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter, anchor_filter I U B r x hx]
      simp only [sum_const, nsmul_eq_mul, card_powersetCard]
      ring

lemma degree_transfer {α : Type} (U : Finset α) (d : α → ℕ)
    (b r : ℕ) (N c : ℝ) (hb : 0 < b) (hN : 0 < N) (hc : 0 < c)
    (hcard : (U.card : ℝ) = N^(r+2))
    (htan : 2*N * (∑ x ∈ U, ((d x : ℝ)-r) * ((d x).choose r : ℝ)) ≤
      (b : ℝ) * (c * (∑ x ∈ U, ((d x).choose r : ℝ)) +
        c^(r+1)*N^2*(b.choose r : ℝ))) :
    (∑ x ∈ U, (d x : ℝ)) ≤ (c*b/N + r)*U.card := by
  let D := c*b/N
  let S := ∑ x ∈ U, ((d x).choose r : ℝ)
  let R := ∑ x ∈ U, ((d x : ℝ)-r) * ((d x).choose r : ℝ)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : 0 < D := div_pos (mul_pos hc hb') hN
  have hn : (0 : ℝ) < U.card := by rw [hcard]; positivity
  have hn' : 0 < U.card := by exact_mod_cast hn
  by_contra hfail
  have hf : (U.card : ℝ)*(D+r) < ∑ x ∈ U, (d x : ℝ) := by
    dsimp [D]
    linarith [lt_of_not_ge hfail]
  have hm := choose_moment U d r D hD.le hn' hf.le
  have hS : 0 < S := by
    have hp : 0 < (U.card : ℝ)*D^r := mul_pos hn (pow_pos hD r)
    have hfct : (0 : ℝ) ≤ r.factorial := by positivity
    dsimp [S]
    nlinarith
  have cov := choose_covariance U d r
  have he : (∑ x ∈ U, (d x : ℝ)*((d x).choose r : ℝ)) = R + r*S := by
    dsimp [R, S]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [he] at cov
  have hf' := mul_lt_mul_of_pos_right hf hS
  have hR : D*S < R := by
    dsimp [S] at hf' ⊢
    nlinarith
  have hND : N*D = c*b := by dsimp [D]; field_simp
  have ht' : 2*N*R ≤ (b : ℝ)*(c*S+c^(r+1)*N^2*(b.choose r : ℝ)) := htan
  have hstrict : N*D*S < (b : ℝ)*c^(r+1)*N^2*(b.choose r : ℝ) := by
    nlinarith [mul_pos hN (sub_pos.mpr hR)]
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hup : (r.factorial : ℝ)*(b.choose r : ℝ) ≤ (b : ℝ)^r := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose b r ▸ Nat.descFactorial_le_pow b r)
  have h1 := mul_lt_mul_of_pos_right hstrict hfact
  have h2 := mul_le_mul_of_nonneg_left hup
    (show (0 : ℝ) ≤ (b : ℝ)*c^(r+1)*N^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hm (show 0 ≤ N*D by positivity)
  have heq : N*D*((U.card : ℝ)*D^r) = (b : ℝ)*c^(r+1)*N^2*(b : ℝ)^r := by
    have hp : N^r*D^r = c^r*(b : ℝ)^r := by rw [← mul_pow, hND, mul_pow]
    rw [hcard, pow_add]
    calc
      N*D*(N^r*N^2*D^r) = (N*D)*N^2*(N^r*D^r) := by ring
      _ = (c*b)*N^2*(c^r*(b : ℝ)^r) := by rw [hND, hp]
      _ = _ := by rw [pow_succ]; ring
  nlinarith

theorem transfer : Transfer := by
  intro ι α I U B t N c ht hti hN hcard hc hin htan
  classical
  let r := t-2
  let d := fun x => (I.filter (fun i => x ∈ B i)).card
  have hb : 0 < I.card := lt_of_lt_of_le (by omega : 0 < t) hti
  have hr : r+2 = t := by dsimp [r]; omega
  have hr' : t-1 = r+1 := by omega
  rw [mass_columns I U B hin]
  apply degree_transfer U d I.card r N c hb hN hc
  · simpa [hr] using hcard
  · calc
      _ = 2*N * (∑ A ∈ I.powersetCard r,
          mass (I \ A) (fun i => B i ∩ support U B A)) := by
        rw [sum_remnant]
      _ = ∑ A ∈ I.powersetCard r,
          2*N * mass (I \ A) (fun i => B i ∩ support U B A) := by rw [mul_sum]
      _ ≤ ∑ A ∈ I.powersetCard r,
          (I.card : ℝ)*(c*(support U B A).card+c^(t-1)*N^2) := by
        apply sum_le_sum
        intro A hA
        exact htan A hA
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_support]
        simp only [sum_const, nsmul_eq_mul, card_powersetCard, hr']
        dsimp [d]
        ring

end Zara
