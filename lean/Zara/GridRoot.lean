import Zara.Result
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Zara

def gridIndex (L : ℕ) : ℕ := ⌊(Real.sqrt (L : ℝ)-1)^2⌋₊

private lemma grid_inflection_value (L g : ℝ) :
    gridCubic L g ((L+2*g-2)/3) = -2*g-2*(L-g-2)^3/27 := by
  unfold gridCubic
  ring

private lemma grid_square_value (s g : ℝ) :
    gridCubic (s^2) g (s^2-s) = s*((s-1)^2-g)*(g+1-(s-1)^2) := by
  unfold gridCubic
  ring

private lemma grid_inflection_product (L g x : ℝ) :
    (3*x^2-2*(L+2*g-2)*x+g*(g+2*L-1))*(x-(L+2*g-2)/3) =
      2*(x-(L+2*g-2)/3)^3+gridCubic L g x-
        gridCubic L g ((L+2*g-2)/3) := by
  unfold gridCubic
  ring

private lemma grid_effective (L g : ℕ) (x : ℝ) :
    cC L ((g : ℝ)+1/2) x 0 - (1/4)*(x-L) = gridCubic L g x := by
  unfold cC cA gridCubic
  ring

theorem grid_root_is_largest {L g : ℕ} {x : ℝ}
    (hroot : gridCubic L g x = 0)
    (hA : 0 < 3*x-((L : ℝ)+2*(g : ℝ)-2))
    (hB : 0 < 3*x^2-2*((L : ℝ)+2*(g : ℝ)-2)*x+
      (g : ℝ)*((g : ℝ)+2*L-1)) :
    ∀ y : ℝ, gridCubic L g y = 0 → y ≤ x := by
  intro y hy
  by_contra hh
  have hxy : x < y := lt_of_not_ge hh
  have hp := grid_positive L g x hA hB hroot.ge y hxy
  have hpy : 0 < gridCubic L g y := by
    simpa only [grid_effective] using hp.2.2
  linarith

theorem grid_root_unique {L g : ℕ} {x y : ℝ}
    (hx : gridCubic L g x = 0)
    (hxA : 0 < 3*x-((L : ℝ)+2*(g : ℝ)-2))
    (hxB : 0 < 3*x^2-2*((L : ℝ)+2*(g : ℝ)-2)*x+
      (g : ℝ)*((g : ℝ)+2*L-1))
    (hy : gridCubic L g y = 0)
    (hyA : 0 < 3*y-((L : ℝ)+2*(g : ℝ)-2))
    (hyB : 0 < 3*y^2-2*((L : ℝ)+2*(g : ℝ)-2)*y+
      (g : ℝ)*((g : ℝ)+2*L-1)) : x = y := by
  exact le_antisymm (grid_root_is_largest hy hyA hyB x hx)
    (grid_root_is_largest hx hxA hxB y hy)

theorem grid_root_eq_radical {L g : ℕ} {x : ℝ}
    (hroot : gridCubic L g x = 0)
    (hA : 0 < 3*x-((L : ℝ)+2*(g : ℝ)-2))
    (hB : 0 < 3*x^2-2*((L : ℝ)+2*(g : ℝ)-2)*x+
      (g : ℝ)*((g : ℝ)+2*L-1))
    (hbound : x ≤ (L : ℝ)-Real.sqrt L)
    (hg : (g : ℝ) = (Real.sqrt L-1)^2) : x = (L : ℝ)-Real.sqrt L := by
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  have he : gridCubic L g ((L : ℝ)-Real.sqrt L) =
      Real.sqrt L*((Real.sqrt L-1)^2-g)*(g+1-(Real.sqrt L-1)^2) := by
    simpa only [hs2] using grid_square_value (Real.sqrt L) g
  have hz : gridCubic L g ((L : ℝ)-Real.sqrt L) = 0 := by
    rw [he, ← hg, sub_self, mul_zero, zero_mul]
  exact le_antisymm hbound (grid_root_is_largest hroot hA hB _ hz)

theorem grid_root_exists (L : ℕ) (hL : 5 ≤ L) :
    ∃ x : ℝ, 0 < x ∧ gridCubic L (gridIndex L) x = 0 ∧
      x ≤ (L : ℝ)-Real.sqrt L ∧
      ((gridIndex L : ℝ) ≠ (Real.sqrt L-1)^2 → x < (L : ℝ)-Real.sqrt L) ∧
      0 < 3*x-((L : ℝ)+2*(gridIndex L : ℝ)-2) ∧
      0 < 3*x^2-2*((L : ℝ)+2*(gridIndex L : ℝ)-2)*x+
        (gridIndex L : ℝ)*((gridIndex L : ℝ)+2*L-1) := by
  let s := Real.sqrt (L : ℝ)
  let z := (s-1)^2
  let g := gridIndex L
  let G : ℝ := g
  let a : ℝ := ((L : ℝ)+2*G-2)/3
  let x₀ : ℝ := (L : ℝ)-s
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hLr : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hs : 2 < s := by nlinarith
  have hz : 0 ≤ z := sq_nonneg _
  have hgz : G ≤ z := Nat.floor_le hz
  have hzg : z < G+1 := Nat.lt_floor_add_one z
  have hgN : 1 ≤ g := by
    change 1 ≤ Nat.floor z
    apply Nat.le_floor
    norm_num only [Nat.cast_one]
    dsimp [z]
    nlinarith
  have hg : (1 : ℝ) ≤ G := by
    change (1 : ℝ) ≤ (g : ℝ)
    exact_mod_cast hgN
  have hr : 0 < (L : ℝ)-G-2 := by dsimp [z] at hgz; nlinarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hax₀ : a < x₀ := by dsimp [a, x₀, z] at *; nlinarith
  have hPa : gridCubic L G a < 0 := by
    rw [show gridCubic L G a = -2*G-2*((L : ℝ)-G-2)^3/27 from
      grid_inflection_value L G]
    nlinarith [pow_pos hr 3]
  have e₀ : gridCubic L G x₀ = s*(z-G)*(G+1-z) := by
    simpa only [hs2] using grid_square_value s G
  have hP₀ : 0 ≤ gridCubic L G x₀ := by
    rw [e₀]
    exact mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hgz)) (sub_pos.mpr hzg).le
  have hcont : Continuous (fun x : ℝ => gridCubic L G x) := by
    unfold gridCubic
    fun_prop
  obtain ⟨x, ⟨hxa, hxx₀⟩, hroot⟩ :=
    intermediate_value_Icc hax₀.le hcont.continuousOn (show
      (0 : ℝ) ∈ Set.Icc (gridCubic L G a) (gridCubic L G x₀) from ⟨hPa.le,hP₀⟩)
  change gridCubic L G x = 0 at hroot
  have hax : a < x := by
    by_contra hh
    have he : x = a := le_antisymm (not_lt.mp hh) hxa
    rw [he] at hroot
    linarith
  have hxA : 0 < 3*x-((L : ℝ)+2*G-2) := by dsimp [a] at hax; linarith
  have hprod : 0 < (3*x^2-2*((L : ℝ)+2*G-2)*x+G*(G+2*L-1))*(x-a) := by
    rw [show (3*x^2-2*((L : ℝ)+2*G-2)*x+G*(G+2*L-1))*(x-a) =
      2*(x-a)^3+gridCubic L G x-gridCubic L G a from
      grid_inflection_product L G x]
    rw [hroot]
    nlinarith [pow_pos (sub_pos.mpr hax) 3]
  have hxB : 0 < 3*x^2-2*((L : ℝ)+2*G-2)*x+G*(G+2*L-1) :=
    (mul_pos_iff_of_pos_right (sub_pos.mpr hax)).mp hprod
  refine ⟨x, ha.trans hax, hroot, hxx₀, ?_, hxA, hxB⟩
  intro hne
  have hglt : G < z := lt_of_le_of_ne hgz hne
  have hPpos : 0 < gridCubic L G x₀ := by
    rw [e₀]
    exact mul_pos (mul_pos (lt_trans (by norm_num) hs) (sub_pos.mpr hglt))
      (sub_pos.mpr hzg)
  by_contra hh
  have he : x = x₀ := le_antisymm hxx₀ (not_lt.mp hh)
  rw [he] at hroot
  linarith

theorem grid_root_leading {t s : ℕ} (ht : 4 ≤ t) (hs : t+2 ≤ s) :
    ∃ x : ℝ, 0 < x ∧ gridCubic ((s-t+3 : ℕ) : ℝ) (gridIndex (s-t+3)) x = 0 ∧
      x ≤ radical t s ∧
      ((¬ ∃ k : ℕ, (k : ℝ) = (Real.sqrt (s-t+3 : ℕ)-1)^2) → x < radical t s) ∧
      Leading t s x ∧
      (∀ y : ℝ, gridCubic ((s-t+3 : ℕ) : ℝ) (gridIndex (s-t+3)) y = 0 → y ≤ x) := by
  let L := s-t+3
  have hL : 5 ≤ L := by dsimp [L]; omega
  obtain ⟨x, hx, hroot, hbound, hstrict, hA, hB⟩ := grid_root_exists L hL
  refine ⟨x, hx, hroot, hbound, ?_, ?_, grid_root_is_largest hroot hA hB⟩
  · intro hnot
    apply hstrict
    intro he
    exact hnot ⟨gridIndex L, he⟩
  · exact grid_bound ht hs rfl hx hA hB hroot.ge

end Zara
