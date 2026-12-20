import Zara.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

private lemma row_sum {ι α : Type} (I : Finset ι) (U : Finset α)
    (B : ι → Finset α) (hi : inside I U B) {i : ι} (h : i ∈ I) :
    (∑ x ∈ U, if x ∈ B i then (1 : ℝ) else 0) = (B i).card := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hi i h)]
  simp

private lemma mass_columns {ι α : Type} (I : Finset ι) (U : Finset α)
    (B : ι → Finset α) (hi : inside I U B) :
    mass I B = ∑ x ∈ U, ((I.filter fun i => x ∈ B i).card : ℝ) := by
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  unfold mass
  exact Finset.sum_congr rfl fun i h => (row_sum I U B hi h).symm

private lemma pair_sum {ι α : Type} (I : Finset ι) (U : Finset α)
    (B : ι → Finset α) (hi : inside I U B) :
    (∑ x ∈ U, ((I.filter fun i => x ∈ B i).card : ℝ)^2) =
      ∑ i ∈ I, ∑ j ∈ I, ((B i ∩ B j).card : ℝ) := by
  simp_rw [← Finset.sum_boole, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hiI
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hjI
  have heq : (∑ x ∈ U, (if x ∈ B i then (1 : ℝ) else 0) *
      (if x ∈ B j then (1 : ℝ) else 0)) =
      ∑ x ∈ U, if x ∈ B i ∩ B j then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxi : x ∈ B i <;> by_cases hxj : x ∈ B j <;> simp [hxi, hxj]
  rw [heq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
  · simp
  · exact Finset.Subset.trans Finset.inter_subset_left (hi i hiI)

theorem crude : Crude := by
  intro ι α I U B L hi ho
  classical
  let D := mass I B
  let M : ℝ := U.card
  let b : ℝ := I.card
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hpair : (∑ i ∈ I, ∑ j ∈ I, ((B i ∩ B j).card : ℝ)) ≤ D + L*b^2 := by
    calc
      _ ≤ ∑ i ∈ I, (((B i).card : ℝ) + (L : ℝ)*b) := by
        apply Finset.sum_le_sum
        intro i hiI
        calc
          _ ≤ ∑ j ∈ I, ((if j = i then ((B i).card : ℝ) else 0) + (L : ℝ)) := by
            apply Finset.sum_le_sum
            intro j hjI
            by_cases hji : j = i
            · subst j
              simp
            · simp only [hji, ↓reduceIte, zero_add]
              exact_mod_cast ho i hiI j hjI (Ne.symm hji)
          _ = (B i).card + (L : ℝ)*b := by simp [Finset.sum_add_distrib, b, hiI, mul_comm]
      _ = D + L*b^2 := by simp [D, mass, b, Finset.sum_add_distrib]; ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ))
    (fun x => ((I.filter fun i => x ∈ B i).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [← mass_columns I U B hi, pair_sum I U B hi] at hc
  have hsq : D^2 ≤ M*(D + (L : ℝ)*b^2) :=
    hc.trans (mul_le_mul_of_nonneg_left hpair hM)
  have hsM := Real.sq_sqrt hM
  have hsL := Real.sq_sqrt (show (0 : ℝ) ≤ L by positivity)
  have hsMp := Real.sqrt_nonneg M
  have hsLp := Real.sqrt_nonneg (L : ℝ)
  have hn : 0 ≤ b * Real.sqrt L * Real.sqrt M := by positivity
  have hz : (b * Real.sqrt L * Real.sqrt M)^2 = (L : ℝ)*b^2*M := by
    rw [mul_pow, mul_pow, hsL, hsM]
    ring
  generalize hzdef : b * Real.sqrt L * Real.sqrt M = z at hn hz ⊢
  change D ≤ M + z
  have hs' : D^2 ≤ M*D+z^2 := by nlinarith [hsq, hz]
  by_contra hcontra
  have hh : M + z < D := lt_of_not_ge hcontra
  have hprod : 0 < (D-M-z)*(D+z) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg hM hn]

private theorem heavy_succ (r L : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hr : Heavy r L lam) : Heavy (r+1) L lam := by
  intro c hc hcl
  have hsl := Real.sq_sqrt hlam.le
  have hsc : Real.sqrt lam < c := by
    have hsn := Real.sqrt_nonneg lam
    nlinarith
  obtain ⟨c', hcleft, hcright⟩ := exists_between hsc
  have hc' : 0 < c' := lt_trans (Real.sqrt_pos.mpr hlam) hcleft
  have hcl' : lam < c'^2 := by nlinarith [Real.sqrt_nonneg lam]
  obtain ⟨K, hK, M₀, hheavy⟩ := hr c' hc' hcl'
  have hgap : 0 < c-c' := sub_pos.mpr hcright
  obtain ⟨N, hN⟩ := exists_nat_gt (1/(c-c'))
  have hNpos : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hgap) hN
  refine ⟨K/c, div_pos hK hc, max M₀ (N^2), ?_⟩
  intro ι α I U B hM hi ho hd
  have hm0 : M₀ ≤ U.card := le_trans (le_max_left _ _) hM
  have hn2 : N^2 ≤ U.card := le_trans (le_max_right _ _) hM
  have hsN : (N : ℝ) ≤ Real.sqrt U.card := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hn2
  have hspos : 0 < Real.sqrt U.card := lt_of_lt_of_le hNpos hsN
  have hgapS : 1 ≤ (c-c')*Real.sqrt U.card := by
    have h1 : 1 < (c-c')*(N : ℝ) := by
      have hh := (div_lt_iff₀ hgap).mp hN
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hsN hgap.le
    linarith
  have hcol : ∀ x ∈ U,
      ((I.filter fun i => x ∈ B i).card : ℝ) ≤ K*(Real.sqrt U.card)^(r+3) := by
    intro x _
    apply hheavy (I.filter fun i => x ∈ B i) U (fun i => (B i).erase x) hm0
    · intro i hiJ
      exact Finset.Subset.trans (Finset.erase_subset x (B i)) (hi i (Finset.mem_filter.mp hiJ).1)
    · intro i hiJ j hjJ hne
      have hiI := (Finset.mem_filter.mp hiJ).1
      have hjI := (Finset.mem_filter.mp hjJ).1
      have hxi := (Finset.mem_filter.mp hiJ).2
      have hxj := (Finset.mem_filter.mp hjJ).2
      have heq : (B i).erase x ∩ (B j).erase x = (B i ∩ B j).erase x := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [heq]
      have hcard := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hxi, hxj⟩)
      have hbound := ho i hiI j hjI hne
      omega
    · intro i hiJ
      have hiI := (Finset.mem_filter.mp hiJ).1
      have hxi := (Finset.mem_filter.mp hiJ).2
      have hcard : (((B i).erase x).card : ℝ)+1=(B i).card := by
        exact_mod_cast Finset.card_erase_add_one hxi
      have hdeg := hd i hiI
      nlinarith
  have hupper : mass I B ≤ (U.card : ℝ)*(K*(Real.sqrt U.card)^(r+3)) := by
    rw [mass_columns I U B hi]
    calc
      _ ≤ ∑ _x ∈ U, K*(Real.sqrt U.card)^(r+3) := Finset.sum_le_sum hcol
      _ = _ := by simp
  have hlower : c*(I.card : ℝ)*Real.sqrt U.card ≤ mass I B := by
    have hh := Finset.sum_le_sum hd
    simpa [mass, mul_comm, mul_left_comm, mul_assoc] using hh
  have heq : (U.card : ℝ)*(K*(Real.sqrt U.card)^(r+3)) =
      (K*(Real.sqrt U.card)^(r+4))*Real.sqrt U.card := by
    calc
      _ = (Real.sqrt U.card)^2*(K*(Real.sqrt U.card)^(r+3)) := by
        rw [Real.sq_sqrt (show (0 : ℝ) ≤ U.card by positivity)]
      _ = _ := by rw [show r+4=(r+3)+1 by omega, pow_succ]; ring
  have hcancel : c*(I.card : ℝ) ≤ K*(Real.sqrt U.card)^(r+4) := by
    apply (mul_le_mul_iff_left₀ hspos).mp
    exact hlower.trans (hupper.trans_eq heq)
  have hout : (I.card : ℝ) ≤ K/c*(Real.sqrt U.card)^(r+4) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      _ ≤ K*(Real.sqrt U.card)^(r+4) := hcancel
      _ = _ := by field_simp
  simpa [Nat.add_assoc] using hout

private theorem heavy_all (r L : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (h : Heavy 0 L lam) : Heavy r L lam := by
  induction r with
  | zero => exact h
  | succ r ih => exact heavy_succ r L lam hlam ih

theorem lift_local (r L : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (h : Heavy 0 L lam) : LocalBound r L lam := by
  intro c hc hcl
  obtain ⟨K, hK, M₀, hheavy⟩ := heavy_all r L lam hlam h c hc hcl
  let T : ℕ := max M₀ 1
  let H : ℝ := (T : ℝ)+1+K*Real.sqrt (L+r)
  have hHpos : 0 < H := by dsimp [H]; positivity
  refine ⟨H, hHpos, ?_⟩
  intro ι α I U B hi ho
  have hb : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt U.card := Real.sqrt_nonneg _
  have hp : 0 ≤ (Real.sqrt U.card)^(r+4) := pow_nonneg hs _
  have hlight : 0 ≤ c*(I.card : ℝ)*Real.sqrt U.card := by positivity
  have hHT : (T : ℝ) ≤ H := by
    have hh : 0 ≤ K*Real.sqrt (L+r) := mul_nonneg hK.le (Real.sqrt_nonneg _)
    dsimp [H]
    linarith
  have hHK : 1+K*Real.sqrt (L+r) ≤ H := by
    dsimp [H]
    linarith [show (0 : ℝ) ≤ (T : ℝ) from Nat.cast_nonneg T]
  by_cases hm : T ≤ U.card
  · let J := I.filter fun i => c*Real.sqrt U.card ≤ ((B i).card : ℝ)
    have hsub : J ⊆ I := Finset.filter_subset _ _
    have hJi : inside J U B := fun i hiJ => hi i (hsub hiJ)
    have hJo : overlap J B (L+r) := fun i hiJ j hjJ hne => ho i (hsub hiJ) j (hsub hjJ) hne
    have hJ : (J.card : ℝ) ≤ K*(Real.sqrt U.card)^(r+3) := by
      apply hheavy J U B (le_trans (le_max_left _ _) hm) hJi hJo
      intro i hiJ
      exact (Finset.mem_filter.mp hiJ).2
    have hsplit : mass I B ≤ c*(I.card : ℝ)*Real.sqrt U.card+mass J B := by
      have hsum : (∑ i ∈ I, ((B i).card : ℝ)) ≤
          ∑ i ∈ I, (c*Real.sqrt U.card +
            if c*Real.sqrt U.card ≤ ((B i).card : ℝ) then ((B i).card : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hh : c*Real.sqrt U.card ≤ ((B i).card : ℝ)
        · simp only [hh, ↓reduceIte]
          nlinarith [mul_nonneg hc.le hs]
        · simp only [hh, ↓reduceIte, add_zero]
          exact (lt_of_not_ge hh).le
      simpa [mass, J, Finset.sum_filter, Finset.sum_add_distrib,
        mul_comm, mul_left_comm, mul_assoc] using hsum
    have hsone : 1 ≤ Real.sqrt U.card := by
      apply Real.one_le_sqrt.mpr
      exact_mod_cast le_trans (le_max_right M₀ 1) hm
    have hMpow : (U.card : ℝ) ≤ (Real.sqrt U.card)^(r+4) := by
      calc
        _ = (Real.sqrt U.card)^2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ _ := pow_le_pow_right₀ hsone (by omega)
    have hjmul : (J.card : ℝ)*Real.sqrt (L+r)*Real.sqrt U.card ≤
        (K*(Real.sqrt U.card)^(r+3))*Real.sqrt (L+r)*Real.sqrt U.card :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _)) hs
    have heq : (K*(Real.sqrt U.card)^(r+3))*Real.sqrt (L+r)*Real.sqrt U.card =
        (K*Real.sqrt (L+r))*(Real.sqrt U.card)^(r+4) := by
      rw [show r+4=(r+3)+1 by omega, pow_succ]
      ring
    have hmassJ : mass J B ≤ (1+K*Real.sqrt (L+r))*(Real.sqrt U.card)^(r+4) := by
      have hh := crude J U B (L+r) hJi hJo
      simp only [Nat.cast_add] at hh
      rw [heq] at hjmul
      nlinarith
    have hcoef := mul_le_mul_of_nonneg_right hHK hp
    have hHb := mul_nonneg hHpos.le hb
    calc
      _ ≤ c*(I.card : ℝ)*Real.sqrt U.card+
          (1+K*Real.sqrt (L+r))*(Real.sqrt U.card)^(r+4) :=
        hsplit.trans (add_le_add (le_refl _) hmassJ)
      _ ≤ _ := by nlinarith
  · have hsmall : (U.card : ℝ) ≤ T := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hm))
    have hmass : mass I B ≤ (T : ℝ)*I.card := by
      have hh : mass I B ≤ ∑ _i ∈ I, (T : ℝ) := by
        apply Finset.sum_le_sum
        intro i hiI
        exact (show ((B i).card : ℝ) ≤ U.card by exact_mod_cast Finset.card_le_card (hi i hiI)).trans hsmall
      simpa [mul_comm] using hh
    have hcoef := mul_le_mul_of_nonneg_right hHT hb
    have hHp := mul_nonneg hHpos.le hp
    nlinarith

end Zara
