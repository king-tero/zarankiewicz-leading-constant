import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite set systems and the hypotheses used in the proof. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Zara

variable {ι α : Type}

def inside (I : Finset ι) (U : Finset α) (B : ι → Finset α) : Prop :=
  ∀ i ∈ I, B i ⊆ U

def overlap (I : Finset ι) (B : ι → Finset α) (L : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ L

def support (U : Finset α) (B : ι → Finset α) (A : Finset ι) : Finset α :=
  U.filter fun x => ∀ i ∈ A, x ∈ B i

def avoids (I : Finset ι) (U : Finset α) (B : ι → Finset α) (t s : ℕ) : Prop :=
  ∀ A ∈ I.powersetCard t, (support U B A).card < s

def mass (I : Finset ι) (B : ι → Finset α) : ℝ :=
  ∑ i ∈ I, ((B i).card : ℝ)

def cA (L z x p : ℝ) : ℝ :=
  3*x - L - 2*z + 3*(1 - 2*p)^2

def cB (L z x p : ℝ) : ℝ :=
  (x-z)*(3*x - 2*L - z) + 3*x*(1-p)^2 - 2*(1-3*p+3*p^2)^2 +
  cA L z x p * (1-2*p)^2

def cC (L z x p : ℝ) : ℝ :=
  (x-L)*(x-z)^2 + (cA L z x p - 2*(1-2*p)^2)*x*(1-p)^2

def CubicBound : Prop :=
  ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α)
    (w L : ℕ) (z : ℝ), inside I U B → overlap I B L → 0 < U.card →
    (∀ i ∈ I, (B i).card = w) → 0 ≤ z → z ≤ w →
    let p : ℝ := (w : ℝ) / U.card
    let x : ℝ := (w : ℝ)^2 / U.card
    0 ≤ cA L z x p → 0 ≤ cB L z x p →
    cC L z x p * I.card ≤ (w : ℝ)^3

def Heavy (r L : ℕ) (lam : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → lam < c^2 →
    ∃ K : ℝ, 0 < K ∧ ∃ M₀ : ℕ,
      ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α),
        M₀ ≤ U.card → inside I U B → overlap I B (L+r) →
        (∀ i ∈ I, c * Real.sqrt U.card ≤ (B i).card) →
        (I.card : ℝ) ≤ K * (Real.sqrt U.card)^(r+3)

def LocalBound (r L : ℕ) (lam : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → lam < c^2 →
    ∃ H : ℝ, 0 < H ∧ ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α),
      inside I U B → overlap I B (L+r) →
      mass I B ≤ c * I.card * Real.sqrt U.card +
        H * ((I.card : ℝ) + (Real.sqrt U.card)^(r+4))

def Crude : Prop :=
  ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α) (L : ℕ),
    inside I U B → overlap I B L →
    mass I B ≤ (U.card : ℝ) + I.card * Real.sqrt L * Real.sqrt U.card

def Tangent (I : Finset ι) (U : Finset α) (B : ι → Finset α)
    (t : ℕ) (N c : ℝ) : Prop :=
  ∀ A ∈ I.powersetCard (t-2),
    let Y := support U B A
    2 * N * mass (I \ A) (fun i => B i ∩ Y) ≤
      I.card * (c * Y.card + c^(t-1) * N^2)

def Transfer : Prop :=
  ∀ {ι α : Type} (I : Finset ι) (U : Finset α) (B : ι → Finset α) (t : ℕ) (N c : ℝ),
    4 ≤ t → t ≤ I.card → 0 < N → (U.card : ℝ) = N^t → 0 < c →
    inside I U B → Tangent I U B t N c →
    mass I B ≤ (c * I.card / N + ((t-2 : ℕ) : ℝ)) * U.card

end Zara
