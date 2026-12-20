import Zara.Basic

/-! Allow the two smaller roots of the cubic to be adjacent integers. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

def CubicAt (L : ℕ) (z q : ℝ) : Prop :=
  ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α)
    (w : ℕ), inside I U B → overlap I B L → 0 < U.card →
    (∀ i ∈ I, (B i).card = w) → z ≤ w → L ≤ w →
    let p : ℝ := (w : ℝ) / U.card
    let x : ℝ := (w : ℝ)^2 / U.card
    0 ≤ cA L z x p → q ≤ cB L z x p →
    (cC L z x p - q*(x-L)) * I.card ≤ (w : ℝ)^3

def PositiveAt (L : ℕ) (z q lam : ℝ) : Prop :=
  ∀ x : ℝ, lam < x →
    0 < cA L z x 0 ∧ q < cB L z x 0 ∧ 0 < cC L z x 0 - q*(x-L)

def gridCubic (L g x : ℝ) : ℝ :=
  x^3 - (L + 2*g - 2)*x^2 + g*(g + 2*L - 1)*x - L*g*(g+1)

end Zara
