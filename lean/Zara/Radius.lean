import Zara.Ordinary
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic

/-! Reduction of the complex spectral radius to nonnegative vertex weights. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical ENNReal NNReal
namespace Zara

def Spectral (t s : ℕ) (lam : ℝ) : Prop :=
  ∀ C : ℝ, lam ^ (t : ℝ)⁻¹ < C →
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V →
      ¬ (completeBipartiteGraph (Fin t) (Fin s)).IsContained G →
      spectralRadius ℂ (G.adjMatrix ℂ) ≤
        ENNReal.ofReal (C * (Fintype.card V : ℝ)^(1 - (t:ℝ)⁻¹))

theorem radius_of_weights {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℝ)
    (hw : ∀ (u : V → ℝ) (r : ℝ), (∀ i, 0 ≤ u i) →
      ∑ i, u i = 1 → D < r →
      (∀ i, r*u i ≤ ∑ j ∈ G.neighborFinset i, u j) → False) :
    spectralRadius ℂ (G.adjMatrix ℂ) ≤ ENNReal.ofReal D := by
  rw [spectralRadius_eq_of_unital]
  refine iSup_le fun z => iSup_le fun hz => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change ‖z‖ ≤ D
  by_contra! h
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  let L : ℝ := ∑ i, ‖v i‖
  have hL : 0 < L := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv.2
    exact sum_pos' (fun _ _ => norm_nonneg _) ⟨i, mem_univ _, norm_pos_iff.mpr hi⟩
  refine hw (fun i => ‖v i‖/L) ‖z‖ (fun i => div_nonneg (norm_nonneg _) hL.le)
    (by rw [← sum_div]; exact div_self hL.ne') h ?_
  intro i
  have he := congrFun hv.apply_eq_smul i
  rw [Matrix.toLin'_apply, G.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [← sum_div, ← mul_div_assoc, ← norm_mul, ← he]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) hL.le

end Zara
