module

public import Cover.Weight

/-!
# Exchange one congruence for its local weight
-/

@[expose] public section
noncomputable section
namespace Cover

open Finset

variable {L M D n : ℕ} {S T : Finset ℕ} {X : ℕ → ℝ}

def avoid (a : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) : ℝ :=
  ∏ n ∈ S, (1 - hit n (a n) x)

def fee (L : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  if (rest L n).Coprime L then
    ∑ m ∈ S with ¬ (rest L n).Coprime m, risk L n m
  else 1 / n

theorem avoid_period (a : ℕ → ℕ) (h : ∀ m ∈ S, m ∣ D) : Per D (avoid a S) := by
  intro x
  refine prod_congr rfl fun m hm => ?_
  rw [(hit_per m (a m)).mono (h m hm)]

theorem avoid_nonneg (a : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) : 0 ≤ avoid a S x :=
  prod_nonneg fun _ _ => sub_nonneg.mpr (hit_le _ _ _)

theorem avoid_le (a : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) : avoid a S x ≤ 1 :=
  prod_le_one₀ (fun _ _ => sub_nonneg.mpr (hit_le _ _ _))
    fun _ _ => sub_le_self _ (hit_nonneg _ _ _)

theorem avoid_union (a : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :
    1 - avoid a S x ≤ ∑ m ∈ S, hit m (a m) x := by
  by_cases h : ∀ m ∈ S, ¬ x ≡ a m [MOD m]
  · have z (m : ℕ) (hm : m ∈ S) : hit m (a m) x = 0 := ite_eq_right (h m hm)
    have o : avoid a S x = 1 := prod_eq_one fun m hm => by rw [z m hm, sub_zero]
    rw [o, sub_self]
    exact sum_nonneg fun _ _ => hit_nonneg _ _ _
  push Not at h
  obtain ⟨m, hm, e⟩ := h
  calc
    _ ≤ 1 := sub_le_self _ (avoid_nonneg a S x)
    _ = hit m (a m) x := (ite_eq_left e).symm
    _ ≤ _ := single_le_sum (f := fun m => hit m (a m) x) (fun _ _ => hit_nonneg _ _ _) hm

/-- The weight in the mean may contain any previously replaced factors. -/
theorem one_exchange (a : ℕ → ℕ) (hM : 0 < M)
    (hn : n ∣ M) (hS : ∀ m ∈ S, m ∣ M) (hT : T ⊆ S)
    (hX : Per M X) (hL : Per L X) (h0 : ∀ x, 0 ≤ X x) (h1 : ∀ x, X x ≤ 1) :
    mean M (fun x => X x * avoid a T x * hit n (a n) x) ≤
    mean M (fun x => X x * avoid a T x * weight L n (a n) x) + fee L S n := by
  have hn0 := Nat.pos_of_dvd_of_pos hn hM
  have hP x := (mul_le_of_le_one_left (avoid_nonneg a T x) (h1 x)).trans (avoid_le a T x)
  have hp x := mul_nonneg (h0 x) (avoid_nonneg a T x)
  by_cases hg : (rest L n).Coprime L
  case neg =>
    rw [fee, ite_eq_right hg, ← mean_hit hM hn0 hn (a n)]
    refine le_trans (mean_mono _ fun x => mul_le_of_le_one_left
      (hit_nonneg _ _ _) (hP x)) (le_add_of_nonneg_left ?_)
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ =>
      mul_nonneg (hp x) (weight_nonneg _ _ _ _))
  let U := T.filter fun m => (rest L n).Coprime m
  let V := T.filter fun m => ¬ (rest L n).Coprime m
  let D := L * ∏ m ∈ U, m
  let Y x := X x * avoid a U x
  have hgcd : n.gcd D = n.gcd L := rest_gcd hg fun _ h => (mem_filter.mp h).2
  have hYM : Per M Y := hX.mul (avoid_period a fun _ hu =>
    hS _ (hT (mem_filter.mp hu).1))
  have hYD : Per D Y := (hL.mono (dvd_mul_right _ _)).mul (avoid_period a
    fun m hm => dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) hm) _)
  have hY0 x : 0 ≤ Y x := mul_nonneg (h0 x) (avoid_nonneg a U x)
  have hY1 x : Y x ≤ 1 := (mul_le_of_le_one_left (avoid_nonneg a U x) (h1 x)).trans (avoid_le a U x)
  have hT' (x : ℕ) : X x * avoid a T x = Y x * avoid a V x := by
    unfold Y
    rw [mul_assoc]
    exact congrArg (X x * ·) (prod_filter_mul_prod_filter_not T
      (fun m => (rest L n).Coprime m) (fun m => 1 - hit m (a m) x)).symm
  let w := weight L n (a n)
  have hcost : mean M (fun x => ∑ m ∈ V, w x * hit m (a m) x) ≤ fee L S n := by
    rw [mean_sum M V (fun m x => w x * hit m (a m) x), fee, ite_eq_left hg]
    refine le_trans (sum_le_sum (g := risk L n) fun m hm => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hT) fun i _ _ => ?_)
    · have hd := hS m (hT (mem_filter.mp hm).1)
      exact weighted_hit hM hn0 hn (Nat.pos_of_dvd_of_pos hd hM) hd L _ _
    · unfold risk
      positivity
  calc
    _ ≤ mean M (fun x => Y x * hit n (a n) x) := by
      refine mean_mono _ fun x => ?_
      rw [hT']
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hY0 x) (avoid_le _ _ _)) (hit_nonneg _ _ _)
    _ = mean M (fun x => Y x * w x) := weight_exchange hYM hYD hn0 hn hgcd _
    _ ≤ mean M (fun x => X x * avoid a T x * w x) +
        mean M (fun x => ∑ m ∈ V, w x * hit m (a m) x) := by
      rw [← mean_add]
      refine mean_mono _ fun x => ?_
      rw [hT', ← mul_sum, ← sub_le_iff_le_add']
      have hw : 0 ≤ w x := weight_nonneg _ _ _ _
      calc
        _ = w x * (Y x * (1 - avoid a V x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (mul_le_of_le_one_left
          (sub_nonneg.mpr (avoid_le _ _ _)) (hY1 x)) (avoid_union a V x)) hw
    _ ≤ _ := add_le_add le_rfl hcost

def localProd (L : ℕ) (a : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) : ℝ :=
  ∏ n ∈ S, (1 - weight L n (a n) x)

theorem exchange_all (a : ℕ → ℕ) (hM : 0 < M) (hL : 0 < L)
    (hS : ∀ m ∈ S, m ∣ M) (hb : ∀ m ∈ S, L < m)
    (hT : T ⊆ S) (hX : Per M X) (hY : Per L X)
    (h0 : ∀ x, 0 ≤ X x) (h1 : ∀ x, X x ≤ 1) :
    mean M (fun x => X x * localProd L a T x) ≤
    mean M (fun x => X x * avoid a T x) + ∑ n ∈ T, fee L S n := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp [localProd, avoid]
  | @insert n T hn ih =>
    obtain ⟨hns, ht⟩ := insert_subset_iff.mp hT
    have hnM := hS n hns
    let F x := X x * (1 - weight L n (a n) x)
    have hfM : Per M F := hX.mul fun x => by
      simp only [(weight_Per L n (a n)).mono ((Nat.gcd_dvd_left n L).trans hnM) x]
    have hfL : Per L F := hY.mul fun x => by
      simp only [(weight_Per L n (a n)).mono (Nat.gcd_dvd_right n L) x]
    have hf0 x : 0 ≤ F x := mul_nonneg (h0 x)
      (sub_nonneg.mpr ((weight_small hL (hb n hns) (a n) x).trans (by norm_num)))
    have hf1 x : F x ≤ 1 := (mul_le_of_le_one_right (h0 x)
      (sub_le_self 1 (weight_nonneg _ _ _ _))).trans (h1 x)
    have step := one_exchange a hM hnM hS ht hX hY h0 h1
    have e₁ : (fun x => X x * localProd L a (insert n T) x) =
        (fun x => F x * localProd L a T x) := by
      funext x
      rw [localProd, prod_insert hn, ← mul_assoc]
      rfl
    have e₂ : (fun x => F x * avoid a T x) = fun x =>
        X x * avoid a T x - X x * avoid a T x * weight L n (a n) x := by
      funext x
      unfold F
      ring
    have e₃ : (fun x => X x * avoid a (insert n T) x) = fun x =>
        X x * avoid a T x - X x * avoid a T x * hit n (a n) x := by
      funext x
      unfold avoid
      rw [prod_insert hn]
      ring
    rw [e₁, e₃, mean_sub, sum_insert hn]
    refine (ih ht hfM hfL hf0 hf1).trans ?_
    rw [e₂, mean_sub]
    linarith

/-- A product lower bound with a finite error for pairs of dependent moduli. -/
theorem finite_sieve (a : ℕ → ℕ) (hM : 0 < M) (hL : 0 < L)
    (hS : ∀ m ∈ S, m ∣ M) (hb : ∀ m ∈ S, L < m) :
    mean M (localProd L a S) ≤ mean M (avoid a S) + ∑ n ∈ S, fee L S n := by
  simpa only [one_mul] using exchange_all a hM hL hS hb (T := S)
    (fun _ h => h) (X := fun _ => 1) (fun _ => rfl) (fun _ => rfl)
    (fun _ => zero_le_one) (fun _ => le_rfl)

end Cover
