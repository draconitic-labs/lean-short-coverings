module

public import Cover.Mean
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Local weights and their interactions
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

def rest (L n : ℕ) := n / n.gcd L

def weight (L n a x : ℕ) : ℝ := ((n.gcd L : ℕ) : ℝ) / n * hit (n.gcd L) a x

def risk (L n m : ℕ) : ℝ := (((n.gcd L).gcd m : ℕ) : ℝ) / ((n : ℝ) * m)

variable {n m L M D a : ℕ} {X : ℕ → ℝ}

theorem rest_mul (L n : ℕ) : rest L n * n.gcd L = n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem rest_large (hL : 0 < L) (h : L < n) : 2 ≤ rest L n := by
  have hq := Nat.le_of_dvd hL (Nat.gcd_dvd_right n L)
  by_contra! hsmall
  have he := rest_mul L n
  have := Nat.mul_le_mul_right (n.gcd L) (show rest L n ≤ 1 by omega)
  rw [he, one_mul] at this
  omega

theorem weight_Per (L n a : ℕ) : Per (n.gcd L) (weight L n a) := by
  intro x
  unfold weight
  rw [hit_per]

theorem weight_nonneg (L n a x : ℕ) : 0 ≤ weight L n a x :=
  mul_nonneg (by positivity) (hit_nonneg _ _ _)

theorem weight_small (hL : 0 < L) (h : L < n) (a x : ℕ) : weight L n a x ≤ 1 / 2 := by
  have h2 := Nat.mul_le_mul_right (n.gcd L) (rest_large hL h)
  rw [rest_mul] at h2
  have hn : 0 < n := hL.trans h
  unfold weight
  refine le_trans (mul_le_of_le_one_right (by positivity) (hit_le _ _ _)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast h2

theorem mean_weight (hM : 0 < M) (hn : 0 < n) (hnM : n ∣ M) (L a : ℕ) :
    mean M (weight L n a) = 1 / (n : ℝ) := by
  have hq := Nat.gcd_pos_of_pos_left L hn
  unfold weight
  rw [mean_scale, mean_hit hM hq ((Nat.gcd_dvd_left n L).trans hnM)]
  field_simp

theorem weighted_hit (hM : 0 < M) (hn : 0 < n) (hnM : n ∣ M)
    (hm : 0 < m) (hmM : m ∣ M) (L a b : ℕ) :
    mean M (fun x => weight L n a x * hit m b x) ≤ risk L n m := by
  have hq := Nat.gcd_pos_of_pos_left L hn
  let u := (n.gcd L).gcd m
  have hle : mean M (fun x => hit m b x * hit u a x) ≤ 1 / (m : ℝ) := by
    rw [← mean_hit hM hm hmM b]
    exact mean_mono _ fun x => mul_le_of_le_one_right (hit_nonneg _ _ _) (hit_le _ _ _)
  unfold weight
  simp_rw [mul_assoc, mul_comm (hit (n.gcd L) a _) (hit m b _)]
  rw [mean_scale, coarsen hq ((Nat.gcd_dvd_left n L).trans hnM)
    ((hit_per m b).mono hmM) (hit_per m b) (q := u) rfl]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
    (by positivity)) (by positivity)) ?_
  unfold risk u
  apply le_of_eq
  field_simp

theorem weight_exchange (hM : Per M X) (hD : Per D X) (hn : 0 < n) (hnM : n ∣ M)
    (hg : n.gcd D = n.gcd L) (a : ℕ) :
    mean M (fun x => X x * hit n a x) = mean M (fun x => X x * weight L n a x) := by
  rw [coarsen hn hnM hM hD hg]
  unfold weight
  simp_rw [mul_left_comm (X _) (((n.gcd L : ℕ) : ℝ) / n)]
  rw [mean_scale]

theorem rest_gcd {T : Finset ℕ} (h0 : (rest L n).Coprime L)
    (h : ∀ m ∈ T, (rest L n).Coprime m) :
    n.gcd (L * ∏ m ∈ T, m) = n.gcd L := by
  have hc := h0.mul_right (Nat.Coprime.prod_right (s := fun m => m) h)
  have hq : n.gcd L ∣ L * ∏ m ∈ T, m :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  calc
    _ = (rest L n * n.gcd L).gcd (L * ∏ m ∈ T, m) := by rw [rest_mul]
    _ = _ := (hc.gcd_mul_left_cancel _).trans (Nat.gcd_eq_left hq)

end Cover
