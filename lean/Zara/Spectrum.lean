import Zara.Tail
import Zara.Radius

/-! Leading rectangular bounds give the same leading constant for the spectral radius. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

private lemma spectral_contradiction {t s : ℕ} {N D c C δ r w : ℝ}
    (ht : 4 ≤ t) (hs : 2 ≤ s) (hN : 1 ≤ N) (hd : D = N^(t-1))
    (hc : 0 < c) (hC : c < C) (hδ : 8*(s:ℝ)*δ = C*(C-c))
    (hn : (t:ℝ) ≤ δ*N)
    (hr : C*D < r) (hw : w ≤ 3*δ*D)
    (hm : r^2 ≤ c*D*r + 2*(s:ℝ)*D*w + 2*(t:ℝ)*N^t) : False := by
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hD : 0 < D := by rw [hd]; exact pow_pos (zero_lt_one.trans_le hN) _
  have he : N^t = D*N := by rw [hd, ← pow_succ, show t-1+1=t by omega]
  have hN' : N^2 ≤ D := by
    rw [hd]
    exact pow_le_pow_right₀ hN (by omega)
  have hδ0 : 0 < δ := by
    have hh := mul_pos (hc.trans hC) (sub_pos.mpr hC)
    rw [← hδ] at hh
    exact pos_of_mul_pos_right hh (by positivity)
  have hsmall : (t:ℝ)*N^t ≤ (s:ℝ)*δ*D^2 := by
    rw [he]
    calc
      _ ≤ δ*N*(D*N) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = δ*D*N^2 := by ring
      _ ≤ δ*D*D := mul_le_mul_of_nonneg_left hN' (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hs1 (show 0 ≤ δ*D^2 by positivity)]
  have hhigh : C*(C-c)*D^2 < r*(r-c*D) := by
    have hx : 0 < C*D := mul_pos (hc.trans hC) hD
    have hy : 0 < (C-c)*D := mul_pos (sub_pos.mpr hC) hD
    have hz : (C-c)*D < r-c*D := by linarith
    nlinarith [mul_lt_mul_of_pos_left hz hx, mul_lt_mul_of_pos_right hr (hy.trans hz)]
  rw [← hδ] at hhigh
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*(s:ℝ)*D by positivity)]

theorem spectral_of_leading {t s : ℕ} {lam : ℝ}
    (ht : 4 ≤ t) (hs : 2 ≤ s) (hl : 0 < lam) (hlb : Leading t s lam) :
    Spectral t s lam := by
  intro C hC
  obtain ⟨c, hc, hcC⟩ := exists_between hC
  obtain ⟨K,hK,hLead⟩ := hlb c hc
  have hc0 := (Real.rpow_pos_of_pos hl _).trans hc
  have hC0 := hc0.trans hcC
  have ht0 : 0 < t := by omega
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  let δ : ℝ := C*(C-c)/(8*s)
  have hδ : 0 < δ := div_pos (mul_pos hC0 (sub_pos.mpr hcC)) (by positivity)
  have hδ' : 8*(s:ℝ)*δ = C*(C-c) := by dsimp [δ]; field_simp
  let M := max K (max ((t:ℝ)/δ) ((s:ℝ)*(K/δ)^t*K/(δ*C)))
  have hKM : K ≤ M := le_max_left _ _
  have hM := (zero_lt_one.trans_le hK).trans_le hKM
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (M^t)
  refine ⟨n₀,?_⟩
  intro V _ G hn hf
  let n : ℝ := Fintype.card V
  have hMn : M^t ≤ n := hn₀.le.trans (Nat.cast_le.mpr hn)
  have hn0 := (pow_pos hM _).trans_le hMn
  let N := n^((t:ℝ)⁻¹)
  let D := n^(1-(t:ℝ)⁻¹)
  have hN : 0 < N := Real.rpow_pos_of_pos hn0 _
  have hD : 0 < D := Real.rpow_pos_of_pos hn0 _
  have hNt : N^t = n := Real.rpow_inv_natCast_pow hn0.le ht0.ne'
  have hMN : M ≤ N := by
    apply (pow_le_pow_iff_left₀ hM.le hN.le ht0.ne').mp
    rwa [hNt]
  have hN1 := hK.trans (hKM.trans hMN)
  have hd : D = N^(t-1) := power_rewrite ht0 hn0
  have hND : N ≤ D := by
    rw [hd]
    simpa only [pow_one] using pow_le_pow_right₀ hN1 (by omega : 1 ≤ t-1)
  have htN : (t:ℝ) ≤ δ*N := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hMN)
  have hkd : (s:ℝ)*(K/δ)^t*K ≤ δ*C*D := by
    rw [mul_comm _ D, ← div_le_iff₀ (mul_pos hδ hC0)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (hMN.trans hND))
  let E := univ.filter (fun i => c*D < ((G.neighborFinset i).card:ℝ))
  have hexc : (E.card:ℝ) ≤ K*D := by
    by_contra! hlarge
    have hK' := zero_lt_one.trans_le hK
    have hnK : K^t ≤ n := (pow_le_pow_left₀ hK'.le hKM _).trans hMn
    have hlead := hLead E univ (fun i => G.neighborFinset i)
      (by simpa [n] using hnK) (by simpa [n,D] using hlarge.le)
      (fun _ _ => subset_univ _) (restrict_free G hf E univ)
    have hE : E.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hK' hD).trans hlarge))
    have hx : (∑ _i ∈ E, c*D) < mass E (fun i => G.neighborFinset i) :=
      sum_lt_sum_of_nonempty hE (fun i hi => (mem_filter.mp hi).2)
    rw [sum_const, nsmul_eq_mul] at hx
    rw [card_univ] at hlead
    change mass E (fun i => G.neighborFinset i) ≤ c*E.card*D at hlead
    linarith
  apply radius_of_weights
  intro u r hu h1 hr he
  have hr0 := (mul_pos hC0 hD).trans hr
  have hlow : ∀ i, i ∉ E → ((G.neighborFinset i).card:ℝ) ≤ c*D :=
    fun i hi => le_of_not_gt fun hx => hi (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hm := tail_mass G ht hs hf hc0 hN hNt.symm hd u hu h1 hr0 he E hlow
  have hw := tail_weight G ht hs hf hD hδ hC0
    (htN.trans (mul_le_mul_of_nonneg_left hND hδ.le)) hK hkd u hu h1 hr he E hexc
  exact spectral_contradiction ht hs hN1 hd hc0 hcC hδ' htN hr hw hm

end Zara
