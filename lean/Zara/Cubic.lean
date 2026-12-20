import Zara.Polynomial

/-! The cubic bound from Gram matrices on ordered tuples of distinct columns. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

variable {ι α : Type}

private def pairSum (U : Finset α) (f : α → ℝ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ U.erase a, f a * f b

private def tripleSum (U : Finset α) (f : α → ℝ) : ℝ :=
  ∑ a ∈ U, ∑ b ∈ U.erase a, ∑ c ∈ (U.erase a).erase b, f a * f b * f c

private theorem pair_formula (U : Finset α) (f : α → ℝ) :
    pairSum U f = (∑ a ∈ U, f a)^2 - ∑ a ∈ U, f a^2 := by
  rw [pairSum, sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← mul_sum, sum_erase_eq_sub ha]
  ring

private theorem triple_formula (U : Finset α) (f : α → ℝ) :
    tripleSum U f = (∑ a ∈ U, f a)^3 -
      3 * (∑ a ∈ U, f a) * (∑ a ∈ U, f a^2) + 2 * (∑ a ∈ U, f a^3) := by
  let M := ∑ a ∈ U, f a
  let N := ∑ a ∈ U, f a^2
  calc
    tripleSum U f = ∑ a ∈ U, f a * pairSum (U.erase a) f := by
      simp only [tripleSum, pairSum, mul_sum, mul_assoc]
    _ = ∑ a ∈ U, (f a * (M^2-N) + f a^2 * (-2*M) + f a^3 * 2) := by
      refine sum_congr rfl fun a ha => ?_
      rw [pair_formula, sum_erase_eq_sub ha, sum_erase_eq_sub ha]
      dsimp [M, N]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
      dsimp [M, N]
      ring

private theorem sum_of_gram (I : Finset ι) (v : ι → ℝ) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, v i * v j := by
  have h := sq_nonneg (∑ i ∈ I, v i)
  rw [sq, sum_mul] at h
  simpa only [mul_sum] using h

private theorem sum_of_kernels {I : Finset ι} {S : Finset α} {K : α → ι → ι → ℝ}
    (h : ∀ a ∈ S, 0 ≤ ∑ i ∈ I, ∑ j ∈ I, K a i j) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, ∑ a ∈ S, K a i j := by
  have h' := sum_nonneg h
  rw [sum_comm] at h'
  simpa only [sum_comm (s := S) (t := I)] using h'

private theorem gram_terms (I : Finset ι) (U : Finset α) (u : ι → α → ℝ) :
    (0 ≤ ∑ i ∈ I, ∑ j ∈ I, ∑ a ∈ U, u i a * u j a) ∧
    (0 ≤ ∑ i ∈ I, ∑ j ∈ I, pairSum U (fun a => u i a * u j a)) ∧
    (0 ≤ ∑ i ∈ I, ∑ j ∈ I, tripleSum U (fun a => u i a * u j a)) := by
  refine ⟨sum_of_kernels fun a _ => sum_of_gram I (fun i => u i a), ?_, ?_⟩
  · unfold pairSum
    refine sum_of_kernels fun a _ => sum_of_kernels fun b _ => ?_
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      sum_of_gram I (fun i => u i a * u i b)
  · unfold tripleSum
    refine sum_of_kernels fun a _ => sum_of_kernels fun b _ => sum_of_kernels fun c _ => ?_
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      sum_of_gram I (fun i => u i a * u i b * u i c)

private def centred (S : Finset α) (p : ℝ) (a : α) : ℝ :=
  (if a ∈ S then (1 : ℝ) else 0) - p

private theorem centre_sum {U S : Finset α} {p : ℝ} (hS : S ⊆ U)
    (h : (S.card : ℝ) = U.card * p) :
    ∑ a ∈ U, centred S p a = 0 := by
  unfold centred
  rw [sum_sub_distrib]
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hS, sum_const, nsmul_eq_mul, h, sub_self]

private theorem affine_moment {U : Finset α} {u v : α → ℝ}
    (hu : ∑ a ∈ U, u a = 0) (hv : ∑ a ∈ U, v a = 0) (A D : ℝ) :
    (∑ a ∈ U, (A * u a + D) * (A * v a + D)) =
    A^2 * (∑ a ∈ U, u a * v a) + U.card * D^2 := by
  calc
    _ = ∑ a ∈ U, (A^2 * (u a * v a) + A*D * (u a + v a) + D^2) := by
      refine sum_congr rfl fun a _ => ?_
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
        hu, hv, sum_const, nsmul_eq_mul]
      ring

private theorem moments {U S T : Finset α} {p x : ℝ} (hS : S ⊆ U)
    (hu : ∑ a ∈ U, centred S p a = 0) (hv : ∑ a ∈ U, centred T p a = 0)
    (hx : (U.card : ℝ) * p^2 = x) :
    let f := fun a => centred S p a * centred T p a
    let q := ((S ∩ T).card : ℝ) - x
    (∑ a ∈ U, f a) = q ∧
    (∑ a ∈ U, f a^2) = (1-2*p)^2 * q + x*(1-p)^2 ∧
    (∑ a ∈ U, f a^3) = (1-3*p+3*p^2)^2 * q + x*(1-p)^2*(1-2*p)^2 := by
  intro f q
  have h₁ : (∑ a ∈ U, f a) = q := by
    have hc : (∑ a ∈ U, (1 * centred S p a + p) * (1 * centred T p a + p)) =
        ((S ∩ T).card : ℝ) := by
      calc
        _ = ∑ a ∈ U, if a ∈ S ∩ T then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun a _ => ?_
          by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> simp [centred, hs, ht]
        _ = _ := by
          rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans hS)]
    rw [affine_moment hu hv, hx, one_pow, one_mul] at hc
    exact eq_sub_of_add_eq hc
  refine ⟨h₁, ?_, ?_⟩
  · have hp (P : Finset α) (a : α) :
        (centred P p a)^2 = (1-2*p) * centred P p a + p*(1-p) := by
      by_cases h : a ∈ P <;> simp only [centred, h, ite_true, ite_false] <;> ring
    calc
      _ = ∑ a ∈ U, ((1-2*p) * centred S p a + p*(1-p)) *
          ((1-2*p) * centred T p a + p*(1-p)) := by
        exact sum_congr rfl fun a _ => by simp only [f, mul_pow, hp]
      _ = _ := by
        rw [affine_moment hu hv, h₁, mul_pow, ← mul_assoc, hx]
  · have hp (P : Finset α) (a : α) :
        (centred P p a)^3 = (1-3*p+3*p^2) * centred P p a + p*(1-p)*(1-2*p) := by
      by_cases h : a ∈ P <;> simp only [centred, h, ite_true, ite_false] <;> ring
    calc
      _ = ∑ a ∈ U, ((1-3*p+3*p^2) * centred S p a + p*(1-p)*(1-2*p)) *
          ((1-3*p+3*p^2) * centred T p a + p*(1-p)*(1-2*p)) := by
        exact sum_congr rfl fun a _ => by simp only [f, mul_pow, hp]
      _ = _ := by
        rw [affine_moment hu hv, h₁, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, hx]

private theorem cubic_expansion {U S T : Finset α} {p x : ℝ} (L z q : ℝ) (hS : S ⊆ U)
    (hu : ∑ a ∈ U, centred S p a = 0) (hv : ∑ a ∈ U, centred T p a = 0)
    (hx : (U.card : ℝ) * p^2 = x) :
    let f := fun a => centred S p a * centred T p a
    let X : ℝ := (S ∩ T).card
    (X-L) * ((X-z)^2-q) = tripleSum U f + cA L z x p * pairSum U f +
      (cB L z x p - q) * (∑ a ∈ U, f a) + (cC L z x p - q*(x-L)) := by
  obtain ⟨h₁, h₂, h₃⟩ := moments hS hu hv hx
  dsimp only
  rw [triple_formula, pair_formula, h₁, h₂, h₃]
  unfold cC cB cA
  ring

private def test (B : ι → Finset α) (L z q : ℝ) (i j : ι) : ℝ :=
  let X : ℝ := (B i ∩ B j).card
  (X-L) * ((X-z)^2-q)

private theorem cubic_lower {I : Finset ι} {U : Finset α} {B : ι → Finset α}
    {L z x p q : ℝ} (hi : inside I U B) (hp : ∀ i ∈ I, ((B i).card : ℝ) = U.card * p)
    (hx : (U.card : ℝ) * p^2 = x) (hA : 0 ≤ cA L z x p) (hB : q ≤ cB L z x p) :
    (I.card : ℝ) * (I.card * (cC L z x p - q*(x-L))) ≤ ∑ i ∈ I, ∑ j ∈ I, test B L z q i j := by
  let u := fun i => centred (B i) p
  have hu (i : ι) (hi' : i ∈ I) : ∑ a ∈ U, u i a = 0 :=
    centre_sum (hi i hi') (hp i hi')
  obtain ⟨h₁, h₂, h₃⟩ := gram_terms I U u
  let f := fun i j a => u i a * u j a
  calc
    _ ≤ (∑ i ∈ I, ∑ j ∈ I, tripleSum U (f i j)) +
        cA L z x p * (∑ i ∈ I, ∑ j ∈ I, pairSum U (f i j)) +
        (cB L z x p - q) * (∑ i ∈ I, ∑ j ∈ I, ∑ a ∈ U, f i j a) +
        (I.card : ℝ) * (I.card * (cC L z x p - q*(x-L))) :=
      le_add_of_nonneg_left (add_nonneg (add_nonneg h₃ (mul_nonneg hA h₂)) (mul_nonneg (sub_nonneg.mpr hB) h₁))
    _ = ∑ i ∈ I, ∑ j ∈ I, (tripleSum U (f i j) + cA L z x p * pairSum U (f i j) +
          (cB L z x p - q) * (∑ a ∈ U, f i j a) + (cC L z x p - q*(x-L))) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ = _ := by
      refine sum_congr rfl fun i hii => sum_congr rfl fun j hj => ?_
      exact (cubic_expansion L z q (hi i hii) (hu i hii) (hu j hj) hx).symm

private theorem cubic_upper {I : Finset ι} {B : ι → Finset α} {L w : ℕ} {z q : ℝ}
    (ho : overlap I B L) (hw : ∀ i ∈ I, (B i).card = w) (hz : 0 ≤ z) (hzw : z ≤ w)
    (hd : 0 ≤ ((w : ℝ) - L) * q) (hgrid : ∀ k : ℕ, k ≤ L → q ≤ ((k : ℝ) - z)^2) :
    (∑ i ∈ I, ∑ j ∈ I, test B L z q i j) ≤ (I.card : ℝ) * (w : ℝ)^3 := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, if i = j then (w : ℝ)^3 else 0 := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases hij : i = j
      · subst j
        simp only [test, inter_self, hw i hi, ite_true]
        calc
          _ ≤ ((w : ℝ) - L) * ((w : ℝ) - z)^2 := by
            rw [mul_sub]
            exact sub_le_self _ hd
          _ ≤ (w : ℝ) * ((w : ℝ) - z)^2 :=
            mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (sq_nonneg _)
          _ ≤ (w : ℝ) * (w : ℝ)^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sub_nonneg.mpr hzw) (sub_le_self _ hz) 2) (Nat.cast_nonneg _)
          _ = _ := by ring
      · rw [ite_eq_right hij]
        have h := ho i hi j hj hij
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Nat.cast_le.mpr h)) (sub_nonneg.mpr (hgrid _ h))
    _ = ∑ _i ∈ I, (w : ℝ)^3 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_ite_eq, ite_eq_left hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem cubic_general {I : Finset ι} {U : Finset α} {B : ι → Finset α}
    {L w : ℕ} {z q : ℝ} (hi : inside I U B) (ho : overlap I B L) (hU : 0 < U.card)
    (hw : ∀ i ∈ I, (B i).card = w) (hz : 0 ≤ z) (hzw : z ≤ w)
    (hd : 0 ≤ ((w : ℝ) - L) * q) (hgrid : ∀ k : ℕ, k ≤ L → q ≤ ((k : ℝ) - z)^2) :
    let p : ℝ := (w : ℝ) / U.card
    let x : ℝ := (w : ℝ)^2 / U.card
    0 ≤ cA L z x p → q ≤ cB L z x p →
    (cC L z x p - q*(x-L)) * I.card ≤ (w : ℝ)^3 := by
  intro p x hA hB
  by_cases hI : I.card = 0
  · rw [hI, Nat.cast_zero, mul_zero]
    positivity
  have hU' : (U.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hU)
  have hp (i : ι) (hii : i ∈ I) : ((B i).card : ℝ) = U.card * p := by
    rw [hw i hii]
    dsimp [p]
    field_simp
  have hx : (U.card : ℝ) * p^2 = x := by
    dsimp [p, x]
    field_simp
  rw [mul_comm]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI) : (0 : ℝ) < I.card)
  exact (cubic_lower hi hp hx hA hB).trans (cubic_upper ho hw hz hzw hd hgrid)

theorem cubic_at (L : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (hgrid : ∀ k : ℕ, k ≤ L → q ≤ ((k : ℝ) - z)^2) : CubicAt L z q := by
  intro ι α I U B w hi ho hU hw hzw hL
  exact cubic_general hi ho hU hw hz hzw (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hL)) hq)
    hgrid

theorem cubic_at_grid (L g : ℕ) : CubicAt L ((g : ℝ) + 1/2) (1/4) := by
  apply cubic_at L _ _ (by positivity) (by positivity)
  intro k _
  have hprod : 0 ≤ ((k : ℝ) - g) * ((k : ℝ) - g - 1) := by
    rcases le_or_gt k g with h | h
    · have h' : (k : ℝ) ≤ g := Nat.cast_le.mpr h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (by linarith)
    · have h' : (g : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
      exact mul_nonneg (by linarith) (by linarith)
  linarith

theorem cubic_at_zero (L : ℕ) (z : ℝ) (hz : 0 ≤ z) : CubicAt L z 0 :=
  cubic_at L z 0 hz le_rfl fun _ _ => sq_nonneg _

theorem cubic_bound : CubicBound := by
  intro ι α I U B w L z hi ho hU hw hz hzw p x hA hB
  simpa only [zero_mul, sub_zero] using
    cubic_general (q := 0) hi ho hU hw hz hzw (by simp) (fun _ _ => sq_nonneg _) hA hB

end Zara
