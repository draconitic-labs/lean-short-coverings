module

public import Cover.Exchange
public import Cover.Witness

/-!
# Dominate the error by counts of multiples
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

def share (N q n : ℕ) : ℝ := if q ∣ n then 1 / (N : ℝ) else 0

theorem share_nonneg (N q n : ℕ) : 0 ≤ share N q n := by
  unfold share
  split <;> positivity

variable {N K B n m q : ℕ} {S : Finset ℕ}

theorem share_mass (hN : 0 < N) (hq : 0 < q)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B * N) :
    ∑ n ∈ S, share N q n ≤ (B : ℝ) / q := by
  have hsub : S ⊆ Ioc 0 (B*N) :=
    fun n hn => mem_Ioc.mpr ⟨hN.trans_le (hb n hn).1, (hb n hn).2⟩
  have hcard : (S.filter (q ∣ ·)).card ≤ B*N/q := by
    simpa only [Nat.Ioc_filter_dvd_card_eq_div] using
      card_le_card (filter_subset_filter (q ∣ ·) hsub)
  have ht := (Nat.mul_le_mul_right q hcard).trans (Nat.div_mul_le_self _ _)
  unfold share
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ht

theorem charge_pair (hN : 0 < N) (hK : 0 < K) (hn : N ≤ n) (hn' : n ≤ B*N)
    (hm : N ≤ m) (hg : (rest (base K) n).Coprime (base K))
    (h : ¬ (rest (base K) n).Coprime m) :
    risk (base K) n m ≤ ∑ p ∈ Ioc K (B*N), ∑ d ∈ (base K).divisors,
        (d : ℝ) * share N (p*d) n * share N (p*d) m := by
  obtain ⟨p, hp, hpn, hpm⟩ := pair_witness hK hg h
  let d := (n.gcd (base K)).gcd m
  have hd : d ∈ (base K).divisors :=
    Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _), (base_pos _).ne'⟩
  have hnp := hN.trans_le hn
  have hmp := hN.trans_le hm
  have hpe : p ∈ Ioc K (B*N) := mem_Ioc.mpr ⟨hp,
    (Nat.le_of_dvd hnp ((dvd_mul_right p d).trans hpn)).trans hn'⟩
  have h₀ (q v : ℕ) : 0 ≤ (v : ℝ) * share N (q*v) n * share N (q*v) m :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (share_nonneg _ _ _)) (share_nonneg _ _ _)
  refine le_trans ?_ (single_le_sum (fun q _ => sum_nonneg (fun v _ => h₀ q v)) hpe)
  refine le_trans ?_ (single_le_sum (fun v _ => h₀ p v) hd)
  have h₁ : share N (p*d) n = 1 / (N : ℝ) := ite_eq_left hpn
  have h₂ : share N (p*d) m = 1 / (N : ℝ) := ite_eq_left hpm
  rw [h₁, h₂, mul_assoc, div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]
  unfold risk
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.mul_le_mul hn hm)

theorem charge_fee (hN : 0 < N) (hK : 0 < K)
    (hb : ∀ n ∈ S, N ≤ n ∧ n ≤ B*N) (hn : n ∈ S) :
    fee (base K) S n ≤ (∑ p ∈ Ioc K (B*N), share N (p^2) n) +
      ∑ p ∈ Ioc K (B*N), ∑ d ∈ (base K).divisors,
        (d : ℝ) * share N (p*d) n * ∑ m ∈ S, share N (p*d) m := by
  unfold fee
  split
  next hg =>
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => share_nonneg _ _ _) ?_
    let T := S.filter fun m => ¬ (rest (base K) n).Coprime m
    let v (m p d : ℕ) := (d : ℝ) * share N (p*d) n * share N (p*d) m
    have h0 m p d : 0 ≤ v m p d :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (share_nonneg _ _ _)) (share_nonneg _ _ _)
    calc
      _ ≤ ∑ m ∈ T, ∑ p ∈ Ioc K (B*N), ∑ d ∈ (base K).divisors, v m p d :=
        sum_le_sum fun m hm => charge_pair hN hK (hb n hn).1 (hb n hn).2
          (hb m (mem_filter.mp hm).1).1 hg (mem_filter.mp hm).2
      _ ≤ ∑ m ∈ S, ∑ p ∈ Ioc K (B*N), ∑ d ∈ (base K).divisors, v m p d :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
          sum_nonneg fun p _ => sum_nonneg fun d _ => h0 m p d
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
  next hg =>
    obtain ⟨p, hp, hpn⟩ := square_witness hg
    have hnp := hN.trans_le (hb n hn).1
    have hpe : p ∈ Ioc K (B*N) :=
      mem_Ioc.mpr ⟨hp, (Nat.le_of_dvd hnp
        ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hpn)).trans (hb n hn).2⟩
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (share_nonneg _ _ _))
        (sum_nonneg fun _ _ => share_nonneg _ _ _))
    refine le_trans ?_ (single_le_sum (fun p _ => share_nonneg N (p^2) n) hpe)
    rw [share, ite_eq_left hpn]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hb n hn).1)

end Cover
