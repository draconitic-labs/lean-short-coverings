module

public import Cover.Weight
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Reciprocal sums for divisors with small prime factors
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

def restricted (L k : ℕ) : Finset ℕ :=
  L.divisors.filter fun d => ∀ p ∈ d.primeFactors, p ≤ k

def reciprocal (L k : ℕ) : ℝ := ∑ d ∈ restricted L k, 1 / (d : ℝ)

theorem reciprocal_nonneg (L k : ℕ) : 0 ≤ reciprocal L k :=
  sum_nonneg fun _ _ => by positivity

theorem reciprocal_start (L : ℕ) : reciprocal L 1 ≤ 1 := by
  have hs : restricted L 1 ⊆ {1} := by
    intro d hd
    obtain ⟨h, h'⟩ := mem_filter.mp hd
    rw [mem_singleton]
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    have ht := h' p (Nat.mem_primeFactors.mpr
      ⟨hp, hpd, (Nat.pos_of_mem_divisors h).ne'⟩)
    exact hp.one_lt.not_ge ht
  calc
    _ ≤ ∑ d ∈ ({1} : Finset ℕ), 1 / (d : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = _ := by simp

/-- At most one new prime is admitted. Division by it maps the new terms
injectively back into the enlarged set. -/
theorem reciprocal_step (L k j r : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ≤ j → k < p → p = r) :
    reciprocal L j ≤ reciprocal L k + (1 / (r : ℝ)) * reciprocal L j := by
  let U := restricted L j
  let V := U.filter fun d => d ∉ restricted L k
  have aux {d} (hd : d ∈ V) : r ∣ d ∧ d / r ∈ U := by
    obtain ⟨hu, hh⟩ := mem_filter.mp hd
    obtain ⟨hl, hb⟩ := mem_filter.mp hu
    have hv : ¬ ∀ p ∈ d.primeFactors, p ≤ k := fun z => hh (mem_filter.mpr ⟨hl, z⟩)
    push Not at hv
    obtain ⟨p, hp, hkp⟩ := hv
    obtain ⟨hprime, hpd, hd0⟩ := Nat.mem_primeFactors.mp hp
    have hr : r ∣ d := by rwa [← h p hprime (hb p hp) hkp]
    have hy := Nat.div_dvd_of_dvd hr
    exact ⟨hr, mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hy.trans (Nat.mem_divisors.mp hl).1, (Nat.mem_divisors.mp hl).2⟩,
      fun p h' => hb p (Nat.primeFactors_mono hy hd0 h')⟩⟩
  have inj : Set.InjOn (fun d => d / r) (V : Set ℕ) := by
    intro u hu v hv e
    exact (Nat.mul_div_cancel' (aux hu).1).symm.trans
      ((congrArg (r * ·) e).trans (Nat.mul_div_cancel' (aux hv).1))
  have small : ∑ d ∈ V, (1 : ℝ) / d ≤ (1 / (r : ℝ)) * reciprocal L j := by
    rw [reciprocal, mul_sum]
    refine sum_le_sum_of_injOn (fun d => d / r) inj ?_ ?_ (fun _ _ _ => by positivity)
    · exact image_subset_iff.mpr fun _ h' => (aux h').2
    · intro d hd
      have he : (r : ℝ) * ↑(d / r) = (d : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (aux hd).1
      rw [one_div, one_div, one_div, ← mul_inv, he]
  have s : U.filter (fun d => d ∈ restricted L k) ⊆ restricted L k :=
    fun _ hd => (mem_filter.mp hd).2
  refine le_trans (le_of_eq (sum_filter_add_sum_filter_not U
    (fun d => d ∈ restricted L k) (fun d => (1 : ℝ) / d)).symm) ?_
  exact add_le_add (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by positivity) small

/-- The square of the product of p/(p-1) over odd primes below 2t+2
is bounded by the telescoping product of u/(u-2) over all odd u in range. -/
theorem reciprocal_sq (L t : ℕ) :
    (reciprocal L (2*t+2))^2 ≤ 4 * (2*(t : ℝ)+1) := by
  induction t with
  | zero =>
    have h := reciprocal_step L 1 2 2 (fun _ _ _ _ => by omega)
    have b : reciprocal L 2 ≤ 2 := by
      norm_num at h
      linarith [reciprocal_start L]
    norm_num
    nlinarith [reciprocal_nonneg L 2]
  | succ t ih =>
    have h := reciprocal_step L (2*t+2) (2*t.succ+2) (2*t+3) (by
      intro p hp h₁ h₂
      rcases hp.eq_two_or_odd with he|he <;> omega)
    let x := reciprocal L (2*t.succ+2)
    let y := reciprocal L (2*t+2)
    let a := 2*(t : ℝ)+3
    have ha : 0 < a := by unfold a; positivity
    have ha1 : 0 ≤ a-1 := by unfold a; linarith [(Nat.cast_nonneg (α := ℝ) t)]
    have hx : 0 ≤ x := reciprocal_nonneg _ _
    have hy : 0 ≤ y := reciprocal_nonneg _ _
    have hy2 : y^2 ≤ 4*(a-2) := by unfold y a; linarith
    have he : x ≤ y + 1 / a * x := by
      rw [show a = ((2*t+3 : ℕ) : ℝ) by simp [a]]
      exact h
    have hxy : (a-1)*x ≤ a*y := by
      field_simp at he
      linarith
    have hsq : ((a-1)*x)^2 ≤ (a*y)^2 :=
      pow_le_pow_left₀ (mul_nonneg ha1 hx) hxy 2
    have hfin : (a-1)^2 * x^2 ≤ (a-1)^2 * (4*a) := by
      nlinarith [mul_le_mul_of_nonneg_left hy2 (sq_nonneg a)]
    have hh : x^2 ≤ 4*a := le_of_mul_le_mul_left hfin
      (by have : 0 < a - 1 := by unfold a; linarith [(Nat.cast_nonneg (α := ℝ) t)]
          positivity)
    rw [Nat.cast_succ, show 2*((t : ℝ)+1)+1 = a by unfold a; ring]
    exact hh

end Cover
