import Zara.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Zara

private lemma band_coeff (s x : ℝ) (hs : 1 < s) (hx : s^2-s < x) :
    0 < cA (s^2) ((s-1)^2) x 0 ∧
    0 < cB (s^2) ((s-1)^2) x 0 ∧
    0 < cC (s^2) ((s-1)^2) x 0 := by
  let d := x - (s^2-s)
  have hd : 0 < d := sub_pos.mpr hx
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hh : 0 < s^2-s := by nlinarith [mul_pos hs0 (sub_pos.mpr hs)]
  have ha : cA (s^2) ((s-1)^2) x 0 = s+1+3*d := by dsimp [cA, d]; ring
  have hb : cB (s^2) ((s-1)^2) x 0 =
      2*(s^2-s)+2*(s+1)*d+3*d^2 := by dsimp [cB, cA, d]; ring
  have hc : cC (s^2) ((s-1)^2) x 0 =
      2*(s^2-s)*d+(s+1)*d^2+d^3 := by dsimp [cC, cA, d]; ring
  rw [ha, hb, hc]
  constructor
  · positivity
  constructor <;> positivity

theorem band_positive (L : ℕ) (hL : 5 ≤ L) :
    PositiveAt L ((Real.sqrt L - 1)^2) 0 ((L : ℝ) - Real.sqrt L) := by
  intro x hx
  let s := Real.sqrt (L : ℝ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hLr : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hs : 1 < s := by nlinarith
  have hcx : s^2-s < x := by simpa [s, hs2] using hx
  have hp := band_coeff s x hs hcx
  rw [hs2] at hp
  simpa [s] using hp

theorem band_at {L : ℕ} {z q lam : ℝ} (h : CubicAt L z q)
    (hpositive : PositiveAt L z q lam) : Heavy 0 L lam := by
  classical
  intro c hc hcl
  have hpos := hpositive (c^2) hcl
  let w : ℕ → ℕ := fun N => ⌊c * Real.sqrt (N : ℝ)⌋₊
  let xx : ℕ → ℝ := fun N => (w N : ℝ)^2 / (N : ℝ)
  let pp : ℕ → ℝ := fun N => (w N : ℝ) / (N : ℝ)
  have htS : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have htR : Tendsto (fun N : ℕ => (w N : ℝ) / Real.sqrt (N : ℝ))
      atTop (𝓝 c) := (tendsto_nat_floor_mul_div_atTop hc.le).comp htS
  have htX : Tendsto xx atTop (𝓝 (c^2)) := by
    simpa only [xx, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using htR.pow 2
  have htP : Tendsto pp atTop (𝓝 0) := by
    have hh := htR.mul (tendsto_inv_atTop_zero.comp htS)
    simp only [mul_zero] at hh
    convert hh using 1
    funext N
    change (w N : ℝ) / (N : ℝ) =
      ((w N : ℝ) / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹
    rw [← div_eq_mul_inv, div_div, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  have htW : Tendsto (fun N : ℕ => (w N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hc htS))
  have htPair := htX.prodMk_nhds htP
  have hA : Tendsto (fun N => cA L z (xx N) (pp N)) atTop
      (𝓝 (cA L z (c^2) 0)) := by
    have hcont : Continuous (fun v : ℝ × ℝ => cA L z v.1 v.2) := by
      unfold cA
      fun_prop
    exact (hcont.tendsto _).comp htPair
  have hB : Tendsto (fun N => cB L z (xx N) (pp N)) atTop
      (𝓝 (cB L z (c^2) 0)) := by
    have hcont : Continuous (fun v : ℝ × ℝ => cB L z v.1 v.2) := by
      unfold cB cA
      fun_prop
    exact (hcont.tendsto _).comp htPair
  have hC : Tendsto (fun N => cC L z (xx N) (pp N) - q*(xx N-L)) atTop
      (𝓝 (cC L z (c^2) 0 - q*(c^2-L))) := by
    have hcont : Continuous (fun v : ℝ × ℝ => cC L z v.1 v.2 - q*(v.1-L)) := by
      unfold cC cA
      fun_prop
    exact (hcont.tendsto _).comp htPair
  let g := (cC L z (c^2) 0 - q*(c^2-L)) / 2
  have hg : 0 < g := half_pos hpos.2.2
  have hev : ∀ᶠ N : ℕ in atTop,
      0 < N ∧ 0 ≤ cA L z (xx N) (pp N) ∧
      q ≤ cB L z (xx N) (pp N) ∧
      g ≤ cC L z (xx N) (pp N) - q*(xx N-L) ∧
      max z (L : ℝ) ≤ (w N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      hA.eventually (eventually_gt_nhds hpos.1),
      hB.eventually (eventually_gt_nhds hpos.2.1),
      hC.eventually (eventually_gt_nhds (show g < cC L z (c^2) 0 - q*(c^2-L) by dsimp [g]; linarith [hpos.2.2])),
      htW.eventually (eventually_ge_atTop (max z (L : ℝ)))] with N hN ha hb hh hw
    exact ⟨lt_of_lt_of_le Nat.zero_lt_one hN, ha.le, hb.le, hh.le, hw⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  let K := c^3 / g
  refine ⟨K, div_pos (pow_pos hc _) hg, M₀, ?_⟩
  intro ι α I U B hN hi ho hd
  obtain ⟨hU, ha, hb, hcc, hmaxw⟩ := hM₀ U.card hN
  have htrim : ∀ i ∈ I, ∃ T : Finset α, T ⊆ B i ∧ T.card = w U.card := by
    intro i hii
    apply Finset.exists_subset_card_eq
    have hw : (w U.card : ℝ) ≤ ((B i).card : ℝ) :=
      (Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))).trans (hd i hii)
    exact_mod_cast hw
  let C : ι → Finset α := fun i => if hii : i ∈ I then
    Classical.choose (htrim i hii) else ∅
  have hsub : ∀ i ∈ I, C i ⊆ B i := by
    intro i hii
    simpa only [C, dite_eq_left hii] using (Classical.choose_spec (htrim i hii)).1
  have hcard : ∀ i ∈ I, (C i).card = w U.card := by
    intro i hii
    simpa only [C, dite_eq_left hii] using (Classical.choose_spec (htrim i hii)).2
  have hic : inside I U C := fun i hii => (hsub i hii).trans (hi i hii)
  have hoc : overlap I C L := by
    intro i hii j hjj hij
    exact (Finset.card_le_card (Finset.inter_subset_inter (hsub i hii) (hsub j hjj))).trans
      (by simpa using ho i hii j hjj hij)
  have hzw : z ≤ (w U.card : ℝ) := (le_max_left _ _).trans hmaxw
  have hwL : L ≤ w U.card := by
    exact_mod_cast (le_max_right z (L : ℝ)).trans hmaxw
  have hcb := h I U C (w U.card) hic hoc hU hcard hzw hwL ha hb
  change (cC L z (xx U.card) (pp U.card) - q*(xx U.card-L)) * (I.card : ℝ) ≤ (w U.card : ℝ)^3 at hcb
  have hw : (w U.card : ℝ) ≤ c * Real.sqrt (U.card : ℝ) :=
    Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
  have hmain : g * (I.card : ℝ) ≤ (c * Real.sqrt (U.card : ℝ))^3 := by
    calc
      _ ≤ (cC L z (xx U.card) (pp U.card) - q*(xx U.card-L)) * (I.card : ℝ) :=
        mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg _)
      _ ≤ (w U.card : ℝ)^3 := hcb
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hw _
  change (I.card : ℝ) ≤ K * Real.sqrt (U.card : ℝ)^(0+3)
  dsimp [K]
  rw [div_mul_eq_mul_div, le_div_iff₀ hg]
  nlinarith [hmain]
end Zara
