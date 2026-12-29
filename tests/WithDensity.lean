import Cover
import FormalConjecturesForMathlib.Data.Set.Density

/-!
Optional compatibility test against Formal Conjectures. Only the density
library is imported. The problem file and its placeholder are not imported.
-/

namespace Compatibility

theorem density_iff (A : Set ℕ) (d : ℝ) : A.HasDensity d ↔ Cover.HasDensity A d := by
  have card (n : ℕ) : (Set.Iio n).ncard = n := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  unfold Cover.HasDensity Cover.fraction
  simp only [Set.HasDensity, Set.partialDensity,
    Set.inter_univ, Set.univ_inter, card]

def IsAlmostCovering (ε : ℝ) (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ d ≤ ε, ({x : ℕ | ∀ n ∈ S, ¬ x ≡ a n [MOD n]} : Set ℕ).HasDensity d

theorem erdos_27 : ¬ (∃ C > (1 : ℝ), ∀ ε > (0 : ℝ), ∀ N ≥ 1, ∃ (S : Finset ℕ) (a : ℕ → ℕ),
    (∀ n ∈ S, N ≤ n ∧ (n : ℝ) ≤ C * N) ∧ IsAlmostCovering ε S a) := by
  rintro ⟨C, hC, h⟩
  refine Cover.erdos_27 ⟨C, hC, ?_⟩
  intro ε hε N hN
  obtain ⟨S, a, hb, d, hle, hd⟩ := h ε hε N hN
  exact ⟨S, a, hb, d, hle, (density_iff _ _).mp hd⟩

#print axioms Compatibility.erdos_27

end Compatibility
