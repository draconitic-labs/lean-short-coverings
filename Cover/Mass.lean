module

public import Cover.Exchange
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# A positive lower bound on the product of the local escape weights
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

open Real

theorem exp_le_escape {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) : exp (-(2 * w)) ≤ 1 - w := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  exact (show 1 ≤ (1-w)*(2*w+1) by nlinarith [mul_nonneg hw0 (show 0 ≤ 1-2*w by linarith)]).trans
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))

theorem card_bound {N B : ℕ} {S : Finset ℕ}
    (h : ∀ n ∈ S, 0 < n ∧ n ≤ B * N) : S.card ≤ B * N := by
  have hs : S ⊆ Ioc 0 (B * N) := fun n hn => mem_Ioc.mpr (h n hn)
  simpa using card_le_card hs

variable {M L N B : ℕ} {S : Finset ℕ}

theorem weight_bound (a : ℕ → ℕ) (hM : 0 < M) (hN : 0 < N)
    (hS : ∀ n ∈ S, n ∣ M) (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) (L : ℕ) :
    mean M (fun x => ∑ n ∈ S, weight L n (a n) x) ≤ B := by
  rw [mean_sum M S (fun n => weight L n (a n))]
  calc
    _ ≤ ∑ _n ∈ S, (1 : ℝ) / N := by
      refine sum_le_sum fun n hn => ?_
      have h := (hb n hn).1
      rw [mean_weight hM (hN.trans_le h) (hS n hn)]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    _ = (S.card : ℝ) / N := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < (N : ℝ))]
      exact_mod_cast card_bound (N := N) (B := B)
        (fun n hn => ⟨hN.trans_le (hb n hn).1, (hb n hn).2⟩)

theorem local_mass (a : ℕ → ℕ) (hM : 0 < M) (hL : 0 < L) (hN : L < N)
    (hS : ∀ n ∈ S, n ∣ M) (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) :
    exp (-(2 * (B : ℝ))) ≤ mean M (localProd L a S) := by
  let z x := ∑ n ∈ S, weight L n (a n) x
  let c := exp (-(2 * (B : ℝ)))
  have hc : 0 < c := exp_pos _
  have hz : mean M z ≤ B := weight_bound a hM (hL.trans hN) hS hb L
  calc
    c ≤ mean M (fun x => c * ((2 * (B : ℝ) + 1) - 2 * z x)) := by
      rw [mean_scale, mean_sub M (fun _ => 2 * (B : ℝ) + 1), mean_const hM, mean_scale]
      exact le_mul_of_one_le_right hc.le (by linarith)
    _ ≤ mean M (localProd L a S) := by
      refine mean_mono _ fun x => ?_
      calc
        _ ≤ c * exp (2 * B - 2 * z x) :=
          mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (2 * B - 2 * z x)]) hc.le
        _ = exp (-(2 * z x)) := by
          unfold c
          rw [← exp_add]
          congr 1
          ring
        _ = ∏ n ∈ S, exp (-(2 * weight L n (a n) x)) := by
          unfold z
          rw [← exp_sum, sum_neg_distrib, ← mul_sum]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => (exp_pos _).le)
          fun n hn => exp_le_escape (weight_nonneg _ _ _ _) (weight_small hL (hN.trans_le (hb n hn).1) (a n) x)

end Cover
