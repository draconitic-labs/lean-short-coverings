module

public import Cover.Mass
public import Cover.Total
public import Mathlib.Data.Set.Card

/-!
# A uniform obstruction to almost covering a fixed-ratio interval
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

open Filter Real
open scoped Topology

def uncovered (S : Finset ℕ) (a : ℕ → ℕ) : Set ℕ :=
  {x | ∀ n ∈ S, ¬ x ≡ a n [MOD n]}

def fraction (A : Set ℕ) (M : ℕ) : ℝ :=
  ((A ∩ Set.Iio M).ncard : ℝ) / M

def HasDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fraction A) atTop (𝓝 d)

def IsAlmostCovering (ε : ℝ) (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ d ≤ ε, HasDensity (uncovered S a) d

theorem fraction_eq_mean (a : ℕ → ℕ) (S : Finset ℕ) (M : ℕ) :
    fraction (uncovered S a) M = mean M (avoid a S) := by
  classical
  have e : uncovered S a ∩ Set.Iio M =
      ((range M).filter (· ∈ uncovered S a) : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, SetLike.mem_coe, mem_filter, mem_range, and_comm]
  have he : avoid a S = fun x => if x ∈ uncovered S a then 1 else 0 := by
    funext x
    split
    next h =>
      refine prod_eq_one fun n hn => ?_
      have hn' : hit n (a n) x = 0 := ite_eq_right (h n hn)
      rw [hn', sub_zero]
    next h =>
      change ¬ ∀ n ∈ S, ¬ x ≡ a n [MOD n] at h
      push Not at h
      obtain ⟨n, hn, he⟩ := h
      have hn' : hit n (a n) x = 1 := ite_eq_left he
      exact prod_eq_zero hn (by rw [hn', sub_self])
  rw [fraction, e, Set.ncard_coe_finset, mean, he, sum_boole, div_eq_mul_inv, mul_comm]

/-- For *every* system and *any* positive common period, an explicit bound.
The integer R sets the cutoff, independently of the number of congruences. -/
theorem period_lower_bound {B R N M : ℕ} {S : Finset ℕ} (a : ℕ → ℕ)
    (hR : 1 ≤ R) (hN : base (cutoff R) < N)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N)
    (hM : 0 < M) (hS : ∀ n ∈ S, n ∣ M) :
    exp (-(2 * (B : ℝ))) - ((B : ℝ) + 4 * (B : ℝ)^2) / R ≤
    fraction (uncovered S a) M := by
  rw [fraction_eq_mean, sub_le_iff_le_add]
  have hL := base_pos (cutoff R)
  exact (local_mass a hM hL hN hS hb).trans
    ((finite_sieve a hM hL hS (fun n hn => hN.trans_le (hb n hn).1)).trans
      (add_le_add le_rfl (total_error hR (hL.trans hN) hb)))

theorem density_lower_bound {B R N : ℕ} {S : Finset ℕ} {a : ℕ → ℕ} {d : ℝ}
    (hR : 1 ≤ R) (hN : base (cutoff R) < N)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) (hd : HasDensity (uncovered S a) d) :
    exp (-(2 * (B : ℝ))) - ((B : ℝ) + 4 * (B : ℝ)^2) / R ≤ d := by
  by_contra! h
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds h))
  let M := (B*N).factorial * (k+1)
  have hm : k ≤ M := Nat.le_succ k |>.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  have hp : 0 < M := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  have hs (n : ℕ) (hn : n ∈ S) : n ∣ M :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial
      (((base_pos _).trans hN).trans_le (hb n hn).1) (hb n hn).2) _
  exact (hk M hm).not_ge (period_lower_bound a hR hN hb hp hs)

/-- The lower bound is uniform in N beyond an explicit threshold. -/
theorem uniform_gap (B : ℕ) : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
    ∀ (S : Finset ℕ) (a : ℕ → ℕ), (∀ n ∈ S, N ≤ n ∧ n ≤ B * N) →
    ∀ d, HasDensity (uncovered S a) d → exp (-(2 * (B : ℝ))) / 2 ≤ d := by
  let c := exp (-(2 * (B : ℝ))) / 2
  have hc : 0 < c := half_pos (exp_pos _)
  obtain ⟨R, hR⟩ := exists_nat_gt (((B : ℝ) + 4 * (B : ℝ)^2) / c)
  have hr : 0 < (R : ℝ) := lt_of_le_of_lt (by positivity) hR
  have h₁ : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hr.ne')
  refine ⟨base (cutoff R) + 1, Nat.succ_pos _, ?_⟩
  intro N hN S a hb d hd
  have hl := density_lower_bound h₁ (show base (cutoff R) < N from hN) hb hd
  have hu := (div_lt_iff₀ hc).mp hR
  have hw : ((B : ℝ) + 4 * (B : ℝ)^2) / R < c :=
    (div_lt_iff₀ hr).mpr (by rwa [mul_comm c])
  unfold c at hw
  linarith

/-- Erdős 27. No single multiplicative width works. -/
theorem erdos_27 : ¬ (∃ C > (1 : ℝ), ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
    ∃ (S : Finset ℕ) (a : ℕ → ℕ),
      (∀ n ∈ S, N ≤ n ∧ (n : ℝ) ≤ C * N) ∧ IsAlmostCovering ε S a) := by
  rintro ⟨C, _, h⟩
  obtain ⟨B, hB⟩ := exists_nat_gt C
  obtain ⟨N, hN, hgap⟩ := uniform_gap B
  have hp := exp_pos (-(2 * (B : ℝ)))
  obtain ⟨S, a, hb, d, hε, hd⟩ := h (exp (-(2 * (B : ℝ))) / 4) (by positivity) N hN
  have ht (n : ℕ) (hn : n ∈ S) : N ≤ n ∧ n ≤ B * N := by
    have hne := (hb n hn).2.trans
      (mul_le_mul_of_nonneg_right hB.le (Nat.cast_nonneg N))
    exact ⟨(hb n hn).1, by exact_mod_cast hne⟩
  have := hgap N le_rfl S a ht d hd
  linarith

end Cover
