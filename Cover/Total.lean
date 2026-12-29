module

public import Cover.Charge
public import Mathlib.Analysis.PSeries

/-!
# Summing the errors
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

variable {K N B : ℕ} {S : Finset ℕ}

theorem reciprocal_tail (hK : 0 < K) (D : ℕ) :
    ∑ p ∈ Ioc K D, ((p : ℝ)^2)⁻¹ ≤ (K : ℝ)⁻¹ := by
  by_cases h : K ≤ D
  · exact (sum_Ioc_inv_sq_le_sub hK.ne' h).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h), sum_empty]
    positivity

theorem sum_squares (hN : 0 < N) (hK : 0 < K)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) :
    (∑ n ∈ S, ∑ p ∈ Ioc K (B*N), share N (p^2) n) ≤ (B : ℝ) / K := by
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ Ioc K (B*N), (B : ℝ) * ((p : ℝ)^2)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have h : 0 < p := hK.trans (mem_Ioc.mp hp).1
      simpa only [Nat.cast_pow, div_eq_mul_inv] using share_mass hN (pow_pos h 2) hb
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (reciprocal_tail hK _) (by positivity)

theorem sum_pairs (hN : 0 < N) (hK : 0 < K)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) :
    (∑ n ∈ S, ∑ p ∈ Ioc K (B*N), ∑ d ∈ (base K).divisors,
        (d : ℝ) * share N (p*d) n * ∑ m ∈ S, share N (p*d) m)
        ≤ (B : ℝ)^2 * (∑ d ∈ (base K).divisors, 1 / (d : ℝ)) / K := by
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ Ioc K (B*N), (B : ℝ)^2 *
        (∑ d ∈ (base K).divisors, 1 / (d : ℝ)) * ((p : ℝ)^2)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have h : 0 < p := hK.trans (mem_Ioc.mp hp).1
      rw [sum_comm, mul_sum, sum_mul]
      refine sum_le_sum fun d hd => ?_
      have h' := Nat.pos_of_mem_divisors hd
      let X := ∑ n ∈ S, share N (p*d) n
      have hX : 0 ≤ X := sum_nonneg fun _ _ => share_nonneg _ _ _
      have hbX : X ≤ (B : ℝ) / ↑(p*d) := share_mass hN (Nat.mul_pos h h') hb
      rw [← sum_mul, ← mul_sum]
      calc
        _ = (d : ℝ) * X^2 := by rw [mul_assoc, sq X]
        _ ≤ (d : ℝ) * ((B : ℝ) / ↑(p*d))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hbX 2) (by positivity)
        _ = _ := by
          push_cast
          field_simp
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_inv _ (K : ℝ)]
      exact mul_le_mul_of_nonneg_left (reciprocal_tail hK _) (by positivity)

theorem fee_bound (hN : 0 < N) (hK : 0 < K)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) :
    (∑ n ∈ S, fee (base K) S n) ≤ ((B : ℝ) + (B : ℝ)^2 *
      (∑ d ∈ (base K).divisors, 1 / (d : ℝ))) / K := by
  refine le_trans (sum_le_sum (fun n hn => charge_fee hN hK hb hn)) ?_
  rw [sum_add_distrib, add_div]
  exact add_le_add (sum_squares hN hK hb) (sum_pairs hN hK hb)

theorem total_error {R : ℕ} (hR : 1 ≤ R) (hN : 0 < N)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) :
    (∑ n ∈ S, fee (base (cutoff R)) S n) ≤ ((B : ℝ) + 4 * (B : ℝ)^2) / R := by
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hr' : 0 < (R : ℝ) := by linarith
  have hk : (R : ℝ)^2 ≤ (cutoff R : ℝ) := by
    unfold cutoff
    push_cast
    nlinarith [sq_nonneg (R : ℝ)]
  refine le_trans (fee_bound hN (cutoff_pos R) hb) ?_
  calc
    _ ≤ ((B : ℝ) + (B : ℝ)^2 * (4 * R)) / (R : ℝ)^2 := by
      have hb' := base_reciprocal hR
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) B)]

end Cover
