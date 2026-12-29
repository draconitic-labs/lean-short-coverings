module

public import Cover.Small

/-!
# The two ways an exchange can cost something
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

def base (K : ℕ) := K.factorial ^ (2*K)

def cutoff (R : ℕ) := 2 * R^2 + 2

theorem cutoff_pos (R : ℕ) : 0 < cutoff R := by unfold cutoff; omega

theorem base_pos (K : ℕ) : 0 < base K := pow_pos (Nat.factorial_pos _) _

theorem prime_le {K p : ℕ} (hp : p.Prime) (hd : p ∣ base K) : p ≤ K :=
  hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)

theorem small_dvd {K p : ℕ} (hK : 0 < K) (hp : p.Prime) (hle : p ≤ K) : p ∣ base K :=
  dvd_pow (hp.dvd_factorial.mpr hle) (by omega)

theorem base_reciprocal {R : ℕ} (hR : 1 ≤ R) :
    (∑ d ∈ (base (cutoff R)).divisors, 1 / (d : ℝ)) ≤ 4 * R := by
  let L := base (cutoff R)
  have e : restricted L (cutoff R) = L.divisors := by
    refine filter_true_of_mem ?_
    intro d hd p hp
    obtain ⟨h, h', _⟩ := Nat.mem_primeFactors.mp hp
    exact prime_le h (h'.trans (Nat.mem_divisors.mp hd).1)
  have h := reciprocal_sq L (R^2)
  rw [← show cutoff R = 2*R^2+2 by rfl, reciprocal, e] at h
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  push_cast at h
  change (∑ d ∈ L.divisors, 1 / (d : ℝ)) ≤ _
  nlinarith

/-- A small prime left over after division by the gcd accounts for a large square. -/
theorem square_witness {K n : ℕ} (h : ¬ (rest (base K) n).Coprime (base K)) :
    ∃ b : ℕ, K < b ∧ b^2 ∣ n := by
  let L := base K
  let q := n.gcd L
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp h)
  have hr : p ∣ rest L n := hp'.trans (Nat.gcd_dvd_left _ _)
  have hl : p ∣ L := hp'.trans (Nat.gcd_dvd_right _ _)
  have hpow : p^(2*K) ∣ L := pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (prime_le hp hl)) _
  have hq : q ∣ n := Nat.gcd_dvd_left _ _
  have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n (base_pos K))
  have hcop : p.Coprime (L / q) := hc.coprime_dvd_left hr
  have hb : p^(2*K) ∣ q := (hcop.pow_left _).dvd_of_dvd_mul_left (by
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact hpow)
  refine ⟨p^K, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le K), ?_⟩
  rw [← pow_mul, Nat.mul_comm K]
  exact hb.trans hq

/-- A remaining dependency gives a common multiple of p*d, with p large and d smooth. -/
theorem pair_witness {K n m : ℕ} (hK : 0 < K)
    (hg : (rest (base K) n).Coprime (base K)) (h : ¬ (rest (base K) n).Coprime m) :
    ∃ p : ℕ, K < p ∧ p * ((n.gcd (base K)).gcd m) ∣ n ∧
      p * ((n.gcd (base K)).gcd m) ∣ m := by
  let L := base K
  let d := (n.gcd L).gcd m
  have hd : d ∣ L := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp h)
  have hr : p ∣ rest L n := hp'.trans (Nat.gcd_dvd_left _ _)
  have hm : p ∣ m := hp'.trans (Nat.gcd_dvd_right _ _)
  have hc : p.Coprime L := hg.coprime_dvd_left hr
  have hl : K < p := lt_of_not_ge fun he =>
    hp.coprime_iff_not_dvd.mp hc (small_dvd hK hp he)
  refine ⟨p, hl, ?_, (hc.coprime_dvd_right hd).mul_dvd_of_dvd_of_dvd hm
    (Nat.gcd_dvd_right _ _)⟩
  exact (Nat.mul_dvd_mul hr (Nat.gcd_dvd_left (n.gcd L) m)).trans
    (dvd_of_eq (rest_mul L n))

end Cover
