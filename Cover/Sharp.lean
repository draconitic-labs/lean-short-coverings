module

public import Cover.Period

/-!
# Comparison with independent choices of residue classes
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

open Real

theorem exp_gap {w : ℝ} (h : 0 ≤ w) : exp (-w) ≤ 1 - w + w^2 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have g : 0 ≤ 1-w+w^2 := by nlinarith [sq_nonneg (w-1)]
  exact le_trans (show 1 ≤ (1-w+w^2)*(w+1) by nlinarith [pow_nonneg h 3])
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) g)

theorem product_gap (S : Finset ℕ) (u : ℕ → ℝ) {t : ℝ}
    (h : ∀ n ∈ S, 0 ≤ u n ∧ u n ≤ 1 ∧ u n ≤ t) :
    exp (-(∑ n ∈ S, u n)) ≤ (∏ n ∈ S, (1-u n)) + t * ∑ n ∈ S, u n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert n T hn ih =>
    have ht : ∀ m ∈ T, 0 ≤ u m ∧ u m ≤ 1 ∧ u m ≤ t :=
      fun m hm => h m (mem_insert_of_mem hm)
    obtain ⟨h₀, h₁, hu⟩ := h n (mem_insert_self _ _)
    have hz : 0 ≤ ∑ m ∈ T, u m := sum_nonneg fun m hm => (ht m hm).1
    have htn := h₀.trans hu
    have he : exp (-(∑ m ∈ T, u m)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
    rw [sum_insert hn, prod_insert hn, neg_add, exp_add]
    calc
      _ ≤ (1-u n+t*u n) * exp (-(∑ m ∈ T, u m)) :=
        mul_le_mul_of_nonneg_right ((exp_gap h₀).trans
          (add_le_add le_rfl (by nlinarith))) (exp_pos _).le
      _ ≤ (1-u n) * ((∏ m ∈ T, (1-u m)) + t * ∑ m ∈ T, u m) + t*u n := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih ht) (by linarith))
          (mul_le_of_le_one_right (mul_nonneg htn h₀) he)
      _ ≤ _ := by nlinarith [mul_nonneg h₀ (mul_nonneg htn hz)]

variable {M B L N R : ℕ} {S : Finset ℕ}

theorem sharp_local (a : ℕ → ℕ) (hM : 0 < M) (hL : 0 < L) (hN : L < N)
    (hS : ∀ n ∈ S, n ∣ M) (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B*N) :
    independent S ≤ mean M (localProd L a S) + (L : ℝ) / N * B := by
  let H := ∑ n ∈ S, 1 / (n : ℝ)
  let z x := ∑ n ∈ S, weight L n (a n) x
  have hn := hL.trans hN
  have ez : mean M z = H := by
    unfold z H
    rw [mean_sum M S (fun n => weight L n (a n))]
    exact sum_congr rfl fun n h => mean_weight hM (hn.trans_le (hb n h).1) (hS n h) L _
  have hz : mean M z ≤ B := weight_bound a hM hn hS hb L
  have hloc (x : ℕ) : exp (-z x) ≤ localProd L a S x + (L : ℝ) / N * z x := by
    refine product_gap S (fun n => weight L n (a n) x) (fun n h => ?_)
    have h₁ := (hb n h).1
    have h₂ : n.gcd L ≤ L := Nat.le_of_dvd hL (Nat.gcd_dvd_right n L)
    refine ⟨weight_nonneg _ _ _ _,
      (weight_small hL (hN.trans_le h₁) _ _).trans (by norm_num), ?_⟩
    unfold weight
    refine le_trans (mul_le_of_le_one_right (by positivity) (hit_le _ _ _)) ?_
    gcongr
  calc
    _ ≤ exp (-H) := by
      unfold H independent
      rw [← sum_neg_distrib, exp_sum]
      refine prod_le_prod₀ (fun n h => ?_) (fun n _ => ?_)
      · have hp : 1 ≤ n := hn.trans_le (hb n h).1
        exact sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast hp))
      · linarith only [add_one_le_exp (-(1 / (n : ℝ)))]
    _ = mean M (fun x => exp (-H) * ((H + 1) - z x)) := by
      rw [mean_scale, mean_sub M (fun _ => H + 1), mean_const hM, ez]
      ring
    _ ≤ mean M (fun x => localProd L a S x + (L : ℝ)/N * z x) := by
      refine mean_mono _ fun x => ?_
      refine le_trans ?_ (hloc x)
      calc
        _ ≤ exp (-H) * exp (H - z x) :=
          mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (H - z x)]) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := by
      rw [mean_add, mean_scale]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))

/-- A uniform two-sided estimate on the best achievable uncovered density
for any specified subset of the interval. -/
theorem comparison (hR : 1 ≤ R) (hN : base (cutoff R) < N)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B*N) :
    (∃ (a : ℕ → ℕ) (d : ℝ), HasDensity (uncovered S a) d ∧ d ≤ independent S) ∧
    (∀ (a : ℕ → ℕ) (d : ℝ), HasDensity (uncovered S a) d →
      independent S - (((B : ℝ) + 4 * (B : ℝ)^2) / R +
        (base (cutoff R) : ℝ) / N * B) ≤ d) := by
  let M := (B*N).factorial
  have hL := base_pos (cutoff R)
  have hn := hL.trans hN
  have hM : 0 < M := Nat.factorial_pos _
  have hS : ∀ n ∈ S, n ∣ M := fun n h =>
    Nat.dvd_factorial (hn.trans_le (hb n h).1) (hb n h).2
  constructor
  · obtain ⟨a, ha⟩ := independent_upper hM hS
    exact ⟨a, _, density_period a hM hS, ha⟩
  intro a d hd
  rw [tendsto_nhds_unique hd (density_period a hM hS), sub_le_iff_le_add, ← add_assoc]
  exact (sharp_local a hM hL hN hS hb).trans (add_le_add
    ((finite_sieve a hM hL hS (fun n h => hN.trans_le (hb n h).1)).trans
      (add_le_add le_rfl (total_error hR hn hb))) le_rfl)

end Cover
