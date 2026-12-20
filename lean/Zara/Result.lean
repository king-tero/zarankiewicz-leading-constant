import Zara.Cubic
import Zara.Band
import Zara.BandGrid
import Zara.Leading
import Mathlib.Tactic.NormNum

/-! Explicit leading coefficients for the prescribed orientation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

def radical (t s : ℕ) : ℝ :=
  (↑(s-t+3) : ℝ) - Real.sqrt (s-t+3 : ℕ)

theorem radical_bounds {t s : ℕ} (hs : t+2 ≤ s) :
    0 < radical t s ∧ radical t s < (↑(s-t+1) : ℝ) := by
  have hL : (5:ℝ) ≤ ↑(s-t+3 : ℕ) := by exact_mod_cast (by omega : 5 ≤ s-t+3)
  have he : (↑(s-t+3) : ℝ) = (↑(s-t+1) : ℝ) + 2 := by
    exact_mod_cast (by omega : s-t+3 = s-t+1+2)
  have hroot := Real.sq_sqrt (show (0:ℝ) ≤ ↑(s-t+3 : ℕ) by positivity)
  have hpos := Real.sqrt_nonneg (↑(s-t+3) : ℝ)
  unfold radical
  constructor <;> nlinarith

theorem strict_improvement {t s : ℕ} (ht : 4 ≤ t) (hs : t+2 ≤ s) :
    radical t s ^ (t:ℝ)⁻¹ < (↑(s-t+1) : ℝ) ^ (t:ℝ)⁻¹ := by
  have ht' : 0 < t := by omega
  obtain ⟨h₁,h₂⟩ := radical_bounds hs
  exact Real.rpow_lt_rpow h₁.le h₂ (by positivity)

theorem zarankiewicz {t s : ℕ} (ht : 4 ≤ t) (hs : t+2 ≤ s) :
    Leading t s (radical t s) := by
  let L := s-t+3
  have hL : 5 ≤ L := by dsimp [L]; omega
  exact from_heavy (r := t-4) (by omega) (by dsimp [L]; omega)
    (radical_bounds hs).1
    (band_at (cubic_at_zero L _ (sq_nonneg _)) (band_positive L hL))


theorem grid_bound {t s L g : ℕ} {lam : ℝ} (ht : 4 ≤ t) (hs : t+2 ≤ s)
    (hL : L = s-t+3) (hlam : 0 < lam)
    (hA : 0 < 3*lam - ((L : ℝ)+2*(g : ℝ)-2))
    (hB : 0 < 3*lam^2 - 2*((L : ℝ)+2*(g : ℝ)-2)*lam +
      (g : ℝ)*((g : ℝ)+2*(L : ℝ)-1))
    (hP : 0 ≤ gridCubic L g lam) : Leading t s lam := by
  exact from_heavy (r := t-4) (by omega) (by omega) hlam
    (band_at (cubic_at_grid L g) (grid_positive L g lam hA hB hP))

theorem four_seven : Leading 4 7 (3518392309 / 1000000000) := by
  apply grid_bound (L := 6) (g := 2) <;> norm_num [gridCubic]

theorem four_seven_coefficient :
    ((3518392309 / 1000000000 : ℝ) ^ ((4:ℕ):ℝ)⁻¹) < 1369576/1000000 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [Real.rpow_inv_natCast_pow (by norm_num) (by decide : (4:ℕ) ≠ 0)]
  norm_num

end Zara
