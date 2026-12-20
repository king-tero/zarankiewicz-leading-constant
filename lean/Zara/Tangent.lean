import Zara.Basic
import Mathlib.Tactic.GCongr

/-! A single affine upper bound in the size of a common support. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

private theorem tangent_small {t : ℕ} {c b H W w N m e : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hw : 0 ≤ w) (hN : 0 < N) (hm : 0 < m)
    (h₁ : 4*H ≤ (c^(t-1) - b^2/c)*N)
    (h₂ : 4*H*W^t*N^(t-1) ≤ (c^(t-1) - b^2/c)*m) (ht : 1 ≤ t)
    (he : e ≤ b*m*w + H*(m + w^t)) (low : w ≤ W*N) :
    2*N*e ≤ m * (c*w^2 + c^(t-1)*N^2) := by
  have hmain : 2*N*(b*m*w) ≤ m * (c*w^2 + (b^2/c)*N^2) := by
    suffices 2*N*b*w ≤ c*w^2 + (b^2/c)*N^2 by
      nlinarith only [mul_le_mul_of_nonneg_left this hm.le]
    apply le_of_mul_le_mul_left _ hc
    field_simp
    nlinarith only [sq_nonneg (c*w - b*N)]
  have hp : w^t ≤ W^t*N^t := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hw low _
  have h₂' := mul_le_mul_of_nonneg_right h₂ (sq_nonneg N)
  rw [mul_assoc (4*H*W^t), ← pow_add, show t-1+2=t+1 by omega, pow_succ] at h₂'
  nlinarith only [hmain, h₂', mul_le_mul_of_nonneg_left he hN.le,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ m*N by positivity),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ H*N by positivity)]

private theorem tangent_large {t : ℕ} {c S W w N m e : ℝ}
    (hc : 0 < c) (hw : 0 ≤ w) (hN : 0 < N) (hm : 0 < m)
    (h₁ : 4 * N ≤ c * m) (h₂ : 4 * S ≤ c * W)
    (he : e ≤ w^2 + m*S*w) (high : W*N ≤ w) :
    2*N*e ≤ m * (c*w^2 + c^(t-1)*N^2) := by
  have hsw : 4*S*N ≤ c*w := by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hN.le,
      mul_le_mul_of_nonneg_left high hc.le]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg w),
    mul_le_mul_of_nonneg_right hsw (show 0 ≤ m*w by positivity),
    mul_le_mul_of_nonneg_left he hN.le,
    show 0 ≤ m*c^(t-1)*N^2 by positivity]

variable {ι α : Type}

theorem restrict_overlap {t s : ℕ} (ht : 2 ≤ t)
    {I : Finset ι} {U : Finset α} {B : ι → Finset α} (h : avoids I U B t s)
    {A : Finset ι} (ha : A ∈ I.powersetCard (t-2)) :
    overlap (I \ A) (fun i => B i ∩ support U B A) (s-1) := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ha
  intro i hi j hj hij
  obtain ⟨hiI, hiA⟩ := mem_sdiff.mp hi
  obtain ⟨hjI, hjA⟩ := mem_sdiff.mp hj
  have hp : insert i (insert j A) ∈ I.powersetCard t := by
    refine mem_powersetCard.mpr ⟨insert_subset hiI (insert_subset hjI hsub), ?_⟩
    rw [card_insert_of_notMem (by simp [hij, hiA]), card_insert_of_notMem hjA, hcard]
    omega
  have hh := h _ hp
  apply le_trans _ (Nat.le_sub_one_of_lt hh)
  apply card_le_card
  intro x hx
  obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
  obtain ⟨hxi, hxA⟩ := mem_inter.mp hxi
  obtain ⟨hxU, hxA⟩ := mem_filter.mp hxA
  refine mem_filter.mpr ⟨hxU, ?_⟩
  intro k hk
  rcases mem_insert.mp hk with hki | hk
  · exact hki.symm ▸ hxi
  rcases mem_insert.mp hk with hkj | hk
  · exact hkj.symm ▸ (mem_inter.mp hxj).1
  exact hxA k hk

theorem all_tangents {t s r L : ℕ} {lam c : ℝ} (ht : t = r+4)
    (hs : s = L+r+1) (hlam : 0 < lam) (hc : 0 < c) (hgap : lam < c^t)
    (hlocal : LocalBound r L lam) (hcrude : Crude) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℝ), K ≤ N →
      ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α),
        K * N^(t-1) ≤ I.card → avoids I U B t s → Tangent I U B t N c := by
  obtain ⟨b, hb', hb''⟩ := exists_between (Real.sqrt_lt_sqrt hlam.le hgap)
  have hb : 0 < b := lt_trans (Real.sqrt_pos.mpr hlam) hb'
  have hb2 : lam < b^2 := (Real.sqrt_lt hlam.le hb.le).mp hb'
  have hb3 : b^2 < c^t := by
    simpa only [Real.sq_sqrt (show 0 ≤ c^t by positivity)] using
      pow_lt_pow_left₀ hb'' hb.le (by decide : (2:ℕ) ≠ 0)
  let D := c^(t-1) - b^2/c
  have hD : 0 < D := by
    refine sub_pos.mpr ((div_lt_iff₀ hc).mpr ?_)
    rw [← pow_succ, show t-1+1=t by omega]
    exact hb3
  obtain ⟨H, hH, hloc⟩ := hlocal b hb hb2
  let S := Real.sqrt ((L+r : ℕ) : ℝ)
  let W := 4*S/c
  let K := max (max (1:ℝ) (4/c)) (max (4*H/D) (4*H*W^t/D))
  have hK : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro N hN ι α I U B hI haf A hA
  have hn : 1 ≤ N := hK.trans hN
  have hp : 0 < N := lt_of_lt_of_le zero_lt_one hn
  have hNp : N ≤ N^(t-1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hn (by omega : 1 ≤ t-1)
  have hm : 0 < (I.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hK) (by positivity)) hI
  let Y := support U B A
  let R := I \ A
  let B' := fun i => B i ∩ Y
  let w := Real.sqrt Y.card
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2 = (Y.card : ℝ) := Real.sq_sqrt (by positivity)
  have hR : (R.card : ℝ) ≤ (I.card : ℝ) :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hi : inside R Y B' := fun _ _ => inter_subset_right
  have ho : overlap R B' (L+r) := by
    simpa only [hs, Nat.add_sub_cancel] using restrict_overlap (by omega) haf hA
  change 2*N*mass R B' ≤ (I.card:ℝ)*(c*(Y.card:ℝ) + c^(t-1)*N^2)
  rw [← hw2]
  by_cases low : w ≤ W*N
  · have h₁ : 4*H/D ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have h₂ : 4*H*W^t/D ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    refine tangent_small (b := b) hc hH hw hp hm ?_ ?_ (by omega) ?_ low
    · rw [mul_comm _ N]
      exact (div_le_iff₀ hD).mp (h₁.trans hN)
    · have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mp h₂)
          (show 0 ≤ N^(t-1) by positivity)
      have hhh := mul_le_mul_of_nonneg_right hI hD.le
      change _ ≤ D*_
      nlinarith only [hh, hhh]
    · have he := hloc R Y B' hi ho
      rw [← ht] at he
      exact he.trans (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR hb.le) hw)
        (mul_le_mul_of_nonneg_left (add_le_add_left hR _) hH.le))
  · refine tangent_large (S := S) hc hw hp hm ?_ ?_ ?_ (le_of_not_ge low)
    · have hKc : 4/c ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
      have ha := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hKc)
        (show 0 ≤ N^(t-1) by positivity)
      nlinarith only [hNp, ha, mul_le_mul_of_nonneg_left hI hc.le]
    · rw [mul_comm c W]
      exact (div_le_iff₀ hc).mp (le_refl W)
    · refine (hcrude R Y B' (L+r) hi ho).trans ?_
      rw [hw2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _)) hw)

end Zara
