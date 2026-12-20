import Zara.Tangent
import Zara.Large
import Zara.Anchors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The leading term, uniform over the rectangular range. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical

namespace Zara

def Leading (t s : ℕ) (lam : ℝ) : Prop :=
  ∀ C : ℝ, lam ^ (t:ℝ)⁻¹ < C →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α),
      K^t ≤ (U.card : ℝ) →
      K * (U.card:ℝ)^(1 - (t:ℝ)⁻¹) ≤ I.card →
      inside I U B → avoids I U B t s →
      mass I B ≤ C * I.card * (U.card:ℝ)^(1 - (t:ℝ)⁻¹)

theorem power_rewrite {t : ℕ} (ht : 0 < t) {n : ℝ} (hn : 0 < n) :
    n^(1 - (t:ℝ)⁻¹) = (n^(t:ℝ)⁻¹)^(t-1) := by
  rw [← Real.rpow_mul_natCast hn.le]
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  congr 1
  rw [Nat.cast_sub ht, Nat.cast_one]
  field_simp

private theorem absorb_error {t : ℕ} (ht : 4 ≤ t) {m N c C : ℝ}
    (hN : 1 ≤ N) (hC : c < C)
    (hm : ((t-2 : ℕ) : ℝ)/(C-c) * N^(t-1) ≤ m) :
    (c*m/N + ((t-2 : ℕ) : ℝ)) * N^t ≤ C*m*N^(t-1) := by
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hh : N ≤ N^(t-1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hN (by omega : 1 ≤ t-1)
  have hmn := le_trans (mul_le_mul_of_nonneg_left hh
    (div_nonneg (Nat.cast_nonneg (t-2)) (sub_pos.mpr hC).le)) hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hC)] at hmn
  have hd : (c*m/N + ((t-2 : ℕ) : ℝ)) * N ≤ C*m := by
    rw [add_mul, div_mul_cancel₀ _ hn.ne']
    linarith
  simpa only [mul_assoc, ← pow_succ', show t-1+1=t by omega] using
    mul_le_mul_of_nonneg_right hd (pow_nonneg hn.le (t-1))


theorem from_heavy {r L t s : ℕ} {lam : ℝ}
    (ht : t = r+4) (hs : s = L+r+1) (hlam : 0 < lam)
    (hheavy : Heavy 0 L lam) : Leading t s lam := by
  intro C hC
  obtain ⟨c, hc, hcC⟩ := exists_between hC
  have ht0 : 0 < t := by omega
  have hroot : 0 < lam^(t:ℝ)⁻¹ := Real.rpow_pos_of_pos hlam _
  have hc0 := hroot.trans hc
  have hgap := pow_lt_pow_left₀ hc hroot.le ht0.ne'
  rw [Real.rpow_inv_natCast_pow hlam.le ht0.ne'] at hgap
  obtain ⟨k, hk, htan⟩ :=
    all_tangents ht hs hlam hc0 hgap (lift_local r L lam hlam hheavy) crude
  let K := max k (max (t:ℝ) (((t-2 : ℕ) : ℝ)/(C-c)))
  have hKk : k ≤ K := le_max_left _ _
  have hK := hk.trans hKk
  refine ⟨K, hK, ?_⟩
  intro ι α I U B hU hI hi ha
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hu : 0 < (U.card:ℝ) := lt_of_lt_of_le (pow_pos hKpos _) hU
  let N := (U.card:ℝ)^(t:ℝ)⁻¹
  have hN : 0 < N := Real.rpow_pos_of_pos hu _
  have hNt : N^t = (U.card:ℝ) := Real.rpow_inv_natCast_pow hu.le ht0.ne'
  have hKN : K ≤ N := by
    apply (pow_le_pow_iff_left₀ hKpos.le hN.le ht0.ne').mp
    rwa [hNt]
  rw [power_rewrite ht0 hu] at hI ⊢
  have hkm := (mul_le_mul_of_nonneg_right hKk (pow_nonneg hN.le (t-1))).trans hI
  have htK : (t:ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hti : t ≤ I.card := by
    have hpow : 1 ≤ N^(t-1) := one_le_pow₀ (hK.trans hKN)
    exact (Nat.cast_le (α := ℝ)).mp
      ((htK.trans (le_mul_of_one_le_right hKpos.le hpow)).trans hI)
  have htr := transfer I U B t N c (by omega) hti hN hNt.symm hc0 hi
    (htan N (hKk.trans hKN) I U B hkm ha)
  have he : ((t-2 : ℕ) : ℝ)/(C-c) ≤ K :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  rw [← hNt] at htr
  exact htr.trans (absorb_error (by omega) (hK.trans hKN) hcC
    ((mul_le_mul_of_nonneg_right he (pow_nonneg hN.le _)).trans hI))

end Zara
