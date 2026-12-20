import Zara.Polynomial

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Zara

theorem grid_positive (L g : ℕ) (lam : ℝ)
    (hA : 0 < 3*lam - ((L : ℝ)+2*(g : ℝ)-2))
    (hB : 0 < 3*lam^2 - 2*((L : ℝ)+2*(g : ℝ)-2)*lam +
      (g : ℝ)*((g : ℝ)+2*(L : ℝ)-1))
    (hP : 0 ≤ gridCubic L g lam) :
    PositiveAt L ((g : ℝ)+1/2) (1/4) lam := by
  intro x hx
  let A : ℝ := (L : ℝ)+2*(g : ℝ)-2
  let B : ℝ := (g : ℝ)*((g : ℝ)+2*(L : ℝ)-1)
  let C : ℝ := (L : ℝ)*(g : ℝ)*((g : ℝ)+1)
  let d := x-lam
  have hd : 0 < d := sub_pos.mpr hx
  change 0 < 3*lam-A at hA
  change 0 < 3*lam^2-2*A*lam+B at hB
  change 0 ≤ lam^3-A*lam^2+B*lam-C at hP
  have hax : 0 < 3*x-A := by dsimp [d] at hd; linarith
  have hbx : 0 < 3*x^2-2*A*x+B := by
    rw [show 3*x^2-2*A*x+B =
      (3*lam^2-2*A*lam+B)+2*(3*lam-A)*d+3*d^2 by dsimp [d]; ring]
    positivity
  have hpx : 0 < x^3-A*x^2+B*x-C := by
    rw [show x^3-A*x^2+B*x-C =
      (lam^3-A*lam^2+B*lam-C)+(3*lam^2-2*A*lam+B)*d+
      (3*lam-A)*d^2+d^3 by dsimp [d]; ring]
    positivity
  have ea : cA L ((g : ℝ)+1/2) x 0 = 3*x-A := by dsimp [cA, A]; ring
  have eb : cB L ((g : ℝ)+1/2) x 0 - 1/4 = 3*x^2-2*A*x+B := by
    dsimp [cB, cA, A, B]
    ring
  have ep : cC L ((g : ℝ)+1/2) x 0 - (1/4)*(x-L) = x^3-A*x^2+B*x-C := by
    dsimp [cC, cA, A, B, C]
    ring
  exact ⟨ea.symm ▸ hax, by linarith [eb, hbx], ep.symm ▸ hpx⟩

end Zara
