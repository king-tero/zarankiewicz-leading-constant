import Zara.GridRoot
import Zara.Spectrum

/-! The leading coefficients for matrices, edge counts and spectral radii. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Zara

theorem turan {t s : ℕ} (ht : 4 ≤ t) (hs : t+2 ≤ s) :
    Ordinary t s (radical t s) :=
  ordinary_of_leading ht (zarankiewicz ht hs)

theorem spectral {t s : ℕ} (ht : 4 ≤ t) (hs : t+2 ≤ s) :
    Spectral t s (radical t s) :=
  spectral_of_leading ht (by omega) (radical_bounds hs).1 (zarankiewicz ht hs)

theorem integer_refinement {t s : ℕ} (ht : 4 ≤ t) (hs : t+2 ≤ s) :
    ∃ x : ℝ, 0 < x ∧ gridCubic ((s-t+3 : ℕ) : ℝ) (gridIndex (s-t+3)) x = 0 ∧
      (∀ y : ℝ, gridCubic ((s-t+3 : ℕ) : ℝ) (gridIndex (s-t+3)) y = 0 → y ≤ x) ∧
      x ≤ radical t s ∧
      ((¬ ∃ k : ℕ, (k : ℝ) = (Real.sqrt (s-t+3 : ℕ)-1)^2) → x < radical t s) ∧
      Leading t s x ∧ Ordinary t s x ∧ Spectral t s x := by
  obtain ⟨x,hx,he,hb,hi,h,hm⟩ := grid_root_leading ht hs
  exact ⟨x,hx,he,hm,hb,hi,h,ordinary_of_leading ht h,spectral_of_leading ht (by omega) hx h⟩

theorem four_seven_all :
    let x : ℝ := 3518392309 / 1000000000
    Leading 4 7 x ∧ Ordinary 4 7 x ∧ Spectral 4 7 x ∧ x^((4 : ℕ):ℝ)⁻¹ < 1369576/1000000 := by
  exact ⟨four_seven, ordinary_of_leading (by decide) four_seven,
    spectral_of_leading (by decide) (by decide) (by norm_num) four_seven, four_seven_coefficient⟩

end Zara
