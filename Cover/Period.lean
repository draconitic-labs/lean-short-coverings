module

public import Cover.Main

/-!
# Natural density for the residual set and averaging over the residues
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

open Filter
open scoped Topology

variable {M : ℕ} {f : ℕ → ℝ}

theorem Per.prefix (hp : Per M f) (q r : ℕ) :
    (∑ i ∈ range (M*q+r), f i) = q * (∑ i ∈ range M, f i) + ∑ i ∈ range r, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm (M*q) M, Nat.add_assoc, sum_range_add]
    have e : (∑ x ∈ range (M*q+r), f (M+x)) = ∑ x ∈ range (M*q+r), f x :=
      sum_congr rfl fun x _ => by rw [Nat.add_comm, hp x]
    rw [e, ih, Nat.cast_succ]
    ring

theorem Per.limit (hp : Per M f) (hM : 0 < M) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Tendsto (fun k => mean k f) atTop (𝓝 (mean M f)) := by
  have hb : 0 ≤ mean M f :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => h0 i)
  have hu : mean M f ≤ 1 := (mean_mono M (Y := fun _ => 1) h1).trans_eq (mean_const hM _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun k : ℕ => (M : ℝ) / k) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with k hk hk0
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hk
  let r := k % M
  let q := k / M
  let z := ∑ i ∈ range r, f i
  have hr : (r : ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt k hM).le
  have hz0 : 0 ≤ z := sum_nonneg fun i _ => h0 i
  have hz1 : z ≤ r := by
    simpa using (sum_le_sum (s := range r) (f := f) (g := fun _ => (1 : ℝ))
      (fun i _ => h1 i))
  have he : (k : ℝ) = M * (q : ℝ) + r := by
    exact_mod_cast (Nat.div_add_mod k M).symm
  have hs : ∑ i ∈ range k, f i = q * (∑ i ∈ range M, f i) + z := by
    simpa only [q, r, z, Nat.div_add_mod] using hp.prefix q r
  have hm : (M : ℝ) * mean M f = ∑ i ∈ range M, f i := by
    unfold mean
    field_simp
  have hi : (k : ℝ) * (mean k f - mean M f) = z - r * mean M f := by
    rw [mul_sub, show (k : ℝ) * mean k f = ∑ i ∈ range k, f i by unfold mean; field_simp,
      hs, ← hm, he]
    ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < k), mul_comm]
  have hka := abs_of_pos (show (0 : ℝ) < k by positivity)
  rw [← hka, ← abs_mul, hi, abs_le]
  have hs0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hb
  have hs1 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) hu
  constructor <;> linarith

theorem density_period {S : Finset ℕ} (a : ℕ → ℕ) (hM : 0 < M)
    (hs : ∀ m ∈ S, m ∣ M) :
    HasDensity (uncovered S a) (mean M (avoid a S)) := by
  have he : fraction (uncovered S a) = fun k => mean k (avoid a S) :=
    funext (fraction_eq_mean a S)
  rw [HasDensity, he]
  exact (avoid_period a hs).limit hM (avoid_nonneg a S) (avoid_le a S)

def independent (S : Finset ℕ) : ℝ := ∏ n ∈ S, (1 - 1 / (n : ℝ))

theorem residue_choice {n : ℕ} (hn : 0 < n) (M : ℕ) (f : ℕ → ℝ) :
    ∃ b, mean M (fun x => (1 - hit n b x) * f x) ≤ (1 - 1 / (n : ℝ)) * mean M f := by
  have h (x : ℕ) : ∑ b ∈ range n, hit n b x = 1 := by
    simpa only [one_mul] using unique_hit hn x (fun _ => 1)
  have he : ∑ b ∈ range n, mean M (fun x => hit n b x * f x) = mean M f := by
    rw [← mean_sum M (range n) (fun b x => hit n b x * f x)]
    simp_rw [← sum_mul, h, one_mul]
  by_contra! hc
  have hlt : mean M f < (∑ _b ∈ range n, (1 / (n : ℝ)) * mean M f) := by
    conv_lhs => rw [← he]
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') fun b _ => ?_
    have hb := hc b
    simp_rw [sub_mul, one_mul, mean_sub] at hb
    linarith
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
    show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp, one_mul] at hlt
  exact lt_irrefl _ hlt

theorem independent_upper {S : Finset ℕ} (hM : 0 < M) (hs : ∀ m ∈ S, m ∣ M) :
    ∃ a, mean M (avoid a S) ≤ independent S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    unfold avoid independent
    simp [mean_const hM]
  | @insert n T hn ih =>
    have hT : ∀ m ∈ T, m ∣ M := fun m hm => hs m (mem_insert_of_mem hm)
    have hp := Nat.pos_of_dvd_of_pos (hs n (mem_insert_self _ _)) hM
    obtain ⟨a, ha⟩ := ih hT
    obtain ⟨b, hb⟩ := residue_choice hp M (avoid a T)
    refine ⟨Function.update a n b, ?_⟩
    have he : avoid (Function.update a n b) (insert n T) =
        fun x => (1 - hit n b x) * avoid a T x := by
      funext x
      unfold avoid
      rw [prod_insert hn, Function.update_self]
      refine congrArg (_ * ·) (prod_congr rfl fun m hm => ?_)
      rw [Function.update_of_ne (show m ≠ n from fun he => hn (he ▸ hm))]
    rw [he, independent, prod_insert hn]
    exact hb.trans (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr
      (div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ n from hp)))))

end Cover
