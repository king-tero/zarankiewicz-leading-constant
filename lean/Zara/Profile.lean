import Zara.Leading

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

private theorem profile_count {ι α : Type} {t s : ℕ}
    (hs : 1 ≤ s) (I : Finset ι) (U : Finset α) (B : ι → Finset α)
    (ha : avoids I U B t s) :
    (t.factorial : ℝ) *
      (∑ x ∈ U, ((I.filter (fun i => x ∈ B i)).card.choose t : ℝ)) ≤
      ((s : ℝ)-1) * (I.card : ℝ)^t := by
  classical
  have hsum : (∑ x ∈ U, ((I.filter (fun i => x ∈ B i)).card.choose t : ℝ)) ≤
      ((s : ℝ)-1) * (I.card.choose t : ℝ) := by
    rw [← sum_support]
    calc
      _ ≤ ∑ _A ∈ I.powersetCard t, ((s : ℝ)-1) := by
        apply sum_le_sum
        intro A hA
        have hh : (support U B A).card ≤ s-1 := by have := ha A hA; omega
        have hh' : ((support U B A).card : ℝ) ≤ (s-1 : ℕ) := by exact_mod_cast hh
        simpa [Nat.cast_sub hs] using hh'
      _ = _ := by simp only [sum_const, nsmul_eq_mul, card_powersetCard]; ring
  have hup : (t.factorial : ℝ) * (I.card.choose t : ℝ) ≤ (I.card : ℝ)^t := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose I.card t ▸
      Nat.descFactorial_le_pow I.card t)
  have hsn' : (0 : ℝ) ≤ (s : ℝ)-1 := by
    have hh : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have h1 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ t.factorial by positivity)
  have h2 := mul_le_mul_of_nonneg_left hup hsn'
  nlinarith

theorem dense_tail {ι α : Type} {t s : ℕ} (ht : 4 ≤ t) (hs : 1 ≤ s)
    (I : Finset ι) (U : Finset α) (B : ι → Finset α)
    (ha : avoids I U B t s) {D : ℝ} (hD : 0 < D)
    (hd : ∀ x ∈ U, D + (t : ℝ) ≤ ((I.filter (fun i => x ∈ B i)).card : ℝ)) :
    (U.card : ℝ) * D^t ≤ (s : ℝ) * (I.card : ℝ)^t := by
  classical
  have _ht0 : 0 < t := by omega
  by_cases hu : U.card = 0
  · simp only [hu, Nat.cast_zero, zero_mul]
    positivity
  have havg : (U.card : ℝ)*(D+t) ≤
      ∑ x ∈ U, ((I.filter (fun i => x ∈ B i)).card : ℝ) := by
    calc
      _ = ∑ _x ∈ U, (D+(t : ℝ)) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hd
  have hm := choose_moment U (fun x => (I.filter (fun i => x ∈ B i)).card)
    t D hD.le (Nat.pos_of_ne_zero hu) havg
  have hc := profile_count hs I U B ha
  have hp : (0 : ℝ) ≤ (I.card : ℝ)^t := by positivity
  nlinarith

theorem high_rows {ι α : Type} {t s : ℕ} (ht : 4 ≤ t) (hs : 1 ≤ s)
    (I : Finset ι) (U : Finset α) (B : ι → Finset α)
    (ha : avoids I U B t s) (hi : inside I U B) {N : ℝ}
    (hN : 0 < N) (hn : (U.card : ℝ) = N^t)
    (hd : ∀ i ∈ I, (2*(s : ℝ))*N^(t-1) ≤ ((B i).card : ℝ)) :
    mass I B ≤ 2*(t : ℝ)*(U.card : ℝ) := by
  classical
  let n : ℝ := U.card
  let m := mass I B
  have hn0 : 0 < n := by dsimp [n]; rw [hn]; positivity
  by_contra hfail
  have hfail' : 2*(t : ℝ)*n < m := lt_of_not_ge hfail
  have hmpos : 0 < m := lt_of_le_of_lt (by positivity) hfail'
  have hb : 0 < I.card := by
    by_contra hh
    have he : I = ∅ := card_eq_zero.mp (by omega)
    simp [m, mass, he] at hmpos
  let D := m/(2*n)
  have hD : 0 < D := div_pos hmpos (by positivity)
  have hDm : 2*n*D = m := by dsimp [D]; field_simp
  have hDt : (t : ℝ) < D := by
    apply (lt_div_iff₀ (show 0 < 2*n by positivity)).mpr
    nlinarith
  have havg : (U.card : ℝ)*(D+t) ≤
      ∑ x ∈ U, ((I.filter (fun i => x ∈ B i)).card : ℝ) := by
    rw [← mass_columns I U B hi]
    change n*(D+t) ≤ m
    nlinarith
  have hmom := choose_moment U (fun x => (I.filter (fun i => x ∈ B i)).card)
    t D hD.le (by exact_mod_cast (show (0 : ℝ) < U.card from hn0)) havg
  have hc := profile_count hs I U B ha
  have hbound : n*D^t ≤ ((s : ℝ)-1)*(I.card : ℝ)^t := hmom.trans hc
  have hrows : 2*(s : ℝ)*N^(t-1)*(I.card : ℝ) ≤ m := by
    have hh := sum_le_sum hd
    simpa [m, mass, mul_comm, mul_left_comm, mul_assoc] using hh
  have hpow : N^(t-1)*N = n := by
    rw [← pow_succ, show t-1+1=t by omega]
    exact hn.symm
  have hDN : (s : ℝ)*(I.card : ℝ) ≤ D*N := by
    have hh := mul_le_mul_of_nonneg_right hrows hN.le
    have hh' : 2*(s : ℝ)*(I.card : ℝ)*n ≤ m*N := by
      calc
        _ = 2*(s : ℝ)*N^(t-1)*(I.card : ℝ)*N := by rw [← hpow]; ring
        _ ≤ _ := hh
    have he : m*N = (2*n)*(D*N) := by rw [← hDm]; ring
    rw [he] at hh'
    apply (mul_le_mul_iff_right₀ (show 0 < 2*n by positivity)).mp
    nlinarith
  have hpower := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (s : ℝ)*(I.card : ℝ)) hDN t
  simp only [mul_pow, ← hn] at hpower
  change (s : ℝ)^t*(I.card : ℝ)^t ≤ D^t*n at hpower
  have hspow : (s : ℝ) ≤ (s : ℝ)^t := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ s by exact_mod_cast hs) (by omega : 1 ≤ t)
  have hbp : (0 : ℝ) < (I.card : ℝ)^t := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hspow hbp.le]

end Zara
