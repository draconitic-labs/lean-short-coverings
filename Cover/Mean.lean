module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Averaging over one period

A residue-class indicator can be coarsened, without changing its weighted mean,
when the weight has an extra period. We use just finite sums and the Chinese
remainder theorem.
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

def mean (M : ℕ) (f : ℕ → ℝ) : ℝ := (M : ℝ)⁻¹ * ∑ x ∈ range M, f x

def Per (D : ℕ) (f : ℕ → ℝ) : Prop := ∀ x, f (x + D) = f x

def hit (n a x : ℕ) : ℝ := if x ≡ a [MOD n] then 1 else 0

variable {M n D q a : ℕ} {X Y : ℕ → ℝ}

theorem mean_add (M : ℕ) (f g : ℕ → ℝ) :
    mean M (fun x => f x + g x) = mean M f + mean M g := by
  simp only [mean, sum_add_distrib, mul_add]

theorem mean_sub (M : ℕ) (f g : ℕ → ℝ) :
    mean M (fun x => f x - g x) = mean M f - mean M g := by
  simp only [mean, sum_sub_distrib, mul_sub]

theorem mean_scale (M : ℕ) (b : ℝ) (f : ℕ → ℝ) :
    mean M (fun x => b * f x) = b * mean M f := by
  simp only [mean, ← mul_sum]
  ring

theorem mean_const (hM : 0 < M) (b : ℝ) : mean M (fun _ => b) = b := by
  have h : (M : ℝ) ≠ 0 := by positivity
  simp [mean, h]

theorem mean_mono (M : ℕ) (h : ∀ x, X x ≤ Y x) : mean M X ≤ mean M Y :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

theorem mean_sum {ι : Type*} (M : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    mean M (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean M (f i) := by
  simp only [mean, ← mul_sum]
  rw [sum_comm]

theorem Per.mul (h : Per D X) (g : Per D Y) : Per D (fun x => X x * Y x) :=
  fun x => by simp only [h x, g x]

theorem Per.mono (h : Per D X) (d : D ∣ M) : Per M X := by
  obtain ⟨k, rfl⟩ := d
  intro x
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

theorem Per.eq (h : Per D X) {i j : ℕ} (he : i ≡ j [MOD D]) : X i = X j := by
  have red (x : ℕ) : X x = X (x % D) := by
    simpa only [Nat.mod_add_div] using h.mono (dvd_mul_right D (x / D)) (x % D)
  exact (red i).trans ((congrArg X he).trans (red j).symm)

theorem Per.shift (h : Per M X) (k : ℕ) :
    mean M (fun x => X (x + k)) = mean M X := by
  have e := sum_range_add X M k
  rw [Nat.add_comm M k, sum_range_add] at e
  have z : ∑ x ∈ range k, X (M + x) = ∑ x ∈ range k, X x :=
    sum_congr rfl fun x _ => by rw [Nat.add_comm, h x]
  rw [z, add_comm (∑ x ∈ range M, X x), add_right_inj] at e
  simp only [mean, Nat.add_comm _ k, e]

theorem hit_per (n a : ℕ) : Per n (hit n a) := by
  intro x
  simp only [hit, Nat.ModEq, Nat.add_mod_right]
  split <;> simp_all

theorem hit_nonneg (n a x : ℕ) : 0 ≤ hit n a x := by
  unfold hit
  split <;> norm_num

theorem hit_le (n a x : ℕ) : hit n a x ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem unique_hit (hn : 0 < n) (x : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range n, f j * hit n j x = f (x % n) := by
  calc
    _ = ∑ j ∈ range n, if j = x % n then f j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      simp [hit, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hj), eq_comm]
    _ = _ := by simp [mem_range.mpr (Nat.mod_lt x hn)]

theorem average_class_eq (hnM : n ∣ M) (hX : Per M X) (hD : Per D X)
    {a b : ℕ} (he : a ≡ b [MOD n.gcd D]) :
    mean M (fun x => X x * hit n a x) = mean M (fun x => X x * hit n b x) := by
  let F (j : ℕ) := mean M (fun x => X x * hit n j x)
  have p : Per n F := by
    intro j
    apply congrArg (mean M)
    funext x
    simp only [hit, Nat.ModEq, Nat.add_mod_right]
    split <;> simp_all
  have r : Per D F := by
    intro j
    have v := (hX.mul ((hit_per n (j + D)).mono hnM)).shift D
    have aux (x : ℕ) : hit n (j + D) (x + D) = hit n j x := by
      simp only [hit]
      split <;> split
      · rfl
      · rename_i h h'
        exact False.elim (h' (Nat.ModEq.add_right_cancel' D h))
      · rename_i h h'
        exact False.elim (h (h'.add_right D))
      · rfl
    simp only [show ∀ x, X (x + D) = X x from hD, aux] at v
    exact v.symm
  obtain ⟨k, hk, hk'⟩ := Nat.chineseRemainder' he
  exact (p.eq hk).symm.trans (r.eq hk')


/-- Average over the residue index in two ways. -/
theorem coarsen_aux (hn : 0 < n) (hnM : n ∣ M) (hX : Per M X) (hD : Per D X)
    (h : n.gcd D = q) (a : ℕ) :
    mean M (fun x => X x * hit q a x) =
    (∑ j ∈ range n, hit q a j) * mean M (fun x => X x * hit n a x) := by
  have hqn : q ∣ n := h ▸ Nat.gcd_dvd_left n D
  calc
    _ = mean M (fun x => ∑ j ∈ range n, hit q a j * (X x * hit n j x)) := by
      refine congrArg (mean M) (funext fun x => ?_)
      simp_rw [mul_left_comm (hit q a _) (X x), ← mul_sum]
      rw [unique_hit hn x (hit q a), (hit_per q a).eq ((Nat.mod_modEq x n).of_dvd hqn)]
    _ = _ := by
      rw [mean_sum M (range n) (fun j x => hit q a j * (X x * hit n j x)), sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mean_scale]
      by_cases hg : j ≡ a [MOD q]
      · rw [average_class_eq hnM hX hD (a := j) (b := a) (by rwa [h])]
      · simp [hit, hg]

theorem mean_hit (hM : 0 < M) (hn : 0 < n) (hnM : n ∣ M) (a : ℕ) :
    mean M (hit n a) = 1 / (n : ℝ) := by
  have h := coarsen_aux hn hnM (X := fun _ => 1) (D := 1)
    (fun _ => rfl) (fun _ => rfl) (Nat.gcd_one_right n) a
  have h1 : hit 1 a = fun _ => 1 := funext fun _ => ite_eq_left Nat.modEq_one
  simp only [h1, one_mul, mean_const hM, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  exact (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).mpr (by rw [mul_comm, ← h])

theorem coarsen (hn : 0 < n) (hnM : n ∣ M) (hX : Per M X) (hD : Per D X)
    (h : n.gcd D = q) (a : ℕ) :
    mean M (fun x => X x * hit n a x) =
    (q : ℝ) / n * mean M (fun x => X x * hit q a x) := by
  have hqn : q ∣ n := h ▸ Nat.gcd_dvd_left n D
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hqn hn
  rw [coarsen_aux hn hnM hX hD h, ← mul_assoc]
  have z := mean_hit hn hq hqn a
  unfold mean at z
  rw [div_eq_mul_inv, mul_assoc (q : ℝ), z]
  field_simp

end Cover
