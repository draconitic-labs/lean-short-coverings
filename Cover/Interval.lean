module

public import Cover.Sharp

/-!
# The sharp limiting value for an interval of integral multiplicative width
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

theorem independent_Ioc {N D : ℕ} (hN : 0 < N) (hD : N ≤ D) :
    independent (Ioc N D) = (N : ℝ) / D := by
  unfold independent
  induction D, hD using Nat.le_induction with
  | base => simp [hN.ne']
  | succ D h ih =>
    have hd := hN.trans_le h
    rw [prod_Ioc_succ_top h, ih, Nat.cast_succ]
    field_simp
    ring

/-- On the interval N < n ≤ BN, independent selection gives the best
possible asymptotic residual density. All quantifiers on N are uniform
over the residue choices. -/
theorem limiting_gap (B : ℕ) (hb : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∃ (a : ℕ → ℕ) (d : ℝ), HasDensity (uncovered (Ioc N (B*N)) a) d ∧ d ≤ 1 / B) ∧
      (∀ (a : ℕ → ℕ) (d : ℝ), HasDensity (uncovered (Ioc N (B*N)) a) d →
        1 / (B : ℝ) - ε ≤ d) := by
  have hε' := half_pos hε
  obtain ⟨R, he⟩ := exists_nat_gt (((B : ℝ) + 4 * (B : ℝ)^2) / (ε/2))
  have hr : 0 < (R : ℝ) := lt_of_le_of_lt (by positivity) he
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hr.ne')
  let L := base (cutoff R)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (((L : ℝ) * B) / (ε/2))
  refine ⟨L+1+Q, ?_⟩
  intro N hN
  have hn : 0 < N := by omega
  have hL : L < N := by omega
  have hQ' := hQ.trans_le (show (Q : ℝ) ≤ N by exact_mod_cast (show Q ≤ N by omega))
  have h₁ : ((B : ℝ) + 4 * (B : ℝ)^2) / R < ε/2 :=
    (div_lt_iff₀ hr).mpr (by rw [mul_comm (ε/2)]; exact (div_lt_iff₀ hε').mp he)
  have h₂ : (L : ℝ) / N * B < ε/2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm (ε / 2)]
    exact (div_lt_iff₀ hε').mp hQ'
  have hx := comparison (B := B) (S := Ioc N (B*N)) hR hL
    (fun n h => ⟨(mem_Ioc.mp h).1.le, (mem_Ioc.mp h).2⟩)
  have hu : independent (Ioc N (B*N)) = 1 / (B : ℝ) := by
    rw [independent_Ioc hn (Nat.le_mul_of_pos_left _ hb), Nat.cast_mul]
    field_simp
  rw [hu] at hx
  refine ⟨hx.1, ?_⟩
  intro a d hd
  exact le_trans (sub_le_sub_left (by change _ + (L : ℝ) / N * B ≤ ε; linarith) _)
    (hx.2 a d hd)

end Cover
