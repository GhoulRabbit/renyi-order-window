import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

noncomputable section
namespace OrderWindow
set_option maxHeartbeats 1000000

/-- The Laguerre moment recurrence, with j = k+1. -/
structure Moments (n : ℝ) (M : ℕ → ℝ) : Prop where
  zero : M 0 = 1
  one : M 1 = 2*n+1
  step : ∀ k : ℕ, ((k:ℝ)+2)*M (k+2) =
    (2*((k:ℝ)+1)+1)*(2*n+1)*M (k+1)+((k:ℝ)+1)^3*M k

def scaled (n : ℝ) (M : ℕ → ℝ) (j : ℕ) := M j / n^j

theorem scale_step {n : ℝ} {M : ℕ → ℝ} (h : Moments n M) (hn : 0 < n) (k : ℕ) :
    ((k:ℝ)+2)*scaled n M (k+2) =
    (2*((k:ℝ)+1)+1)*(2+1/n)*scaled n M (k+1)+
      ((k:ℝ)+1)^3*(1/n)^2*scaled n M k := by
  unfold scaled
  rw [← mul_div_assoc, h.step k, pow_add, pow_succ]
  field_simp
  ring

theorem scaled_nonneg {n : ℝ} {M : ℕ → ℝ} (h : Moments n M) (hn : 0 < n)
    (j : ℕ) : 0 ≤ scaled n M j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [scaled,h.zero]
  | one => simp only [scaled,h.one]; positivity
  | more k ih0 ih1 =>
    apply nonneg_of_mul_nonneg_right _ (show 0 < (k:ℝ)+2 by positivity)
    rw [scale_step h hn]
    positivity

/-- The same comparison applies at every moment order. -/
theorem scaled_antitone {n m : ℝ} {M N : ℕ → ℝ} (h : Moments n M) (g : Moments m N)
    (hm : 0 < m) (hmn : m ≤ n) (j : ℕ) : scaled n M j ≤ scaled m N j := by
  have hn := hm.trans_le hmn
  have hinv : 1/n ≤ 1/m := one_div_le_one_div_of_le hm hmn
  induction j using Nat.twoStepInduction with
  | zero => simp [scaled,h.zero,g.zero]
  | one =>
    simp only [scaled,h.one,g.one,pow_one]
    rw [add_div,add_div (2*m),mul_div_cancel_right₀ _ hn.ne',mul_div_cancel_right₀ _ hm.ne']
    linarith
  | more k ih0 ih1 =>
    have h0 := scaled_nonneg g hm k
    have h1 := scaled_nonneg g hm (k+1)
    have h2 := scaled_nonneg h hn k
    have h3 := scaled_nonneg h hn (k+1)
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+2 by positivity)
    rw [scale_step h hn,scale_step g hm]
    gcongr

/-- Multiplication by j! makes the recurrence integral. -/
def pair64 : ℕ → ℕ × ℕ
  | 0 => (1,129)
  | k+1 =>
    let p := pair64 k
    (p.2, (2*(k+1)+1)*129*p.2+(k+1)^4*p.1)

theorem pair64_correct {M : ℕ → ℝ} (h : Moments 64 M) (k : ℕ) :
    ((pair64 k).1:ℝ) = (k.factorial:ℝ)*M k ∧
    ((pair64 k).2:ℝ) = ((k+1).factorial:ℝ)*M (k+1) := by
  induction k with
  | zero => norm_num [pair64,h.zero,h.one]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [pair64,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,ih.2,ih.1]
    rw [Nat.factorial_succ (k+1),Nat.factorial_succ k]
    push_cast
    linear_combination -((k:ℝ)+1)*(k.factorial:ℝ)*h.step k

set_option maxRecDepth 6000 in
theorem anchor_integer :
    50 * 5^48 * (pair64 48).1 < 1344^48 * Nat.factorial 48 := by
  decide

theorem anchor {M : ℕ → ℝ} (h : Moments 64 M) :
    50 * 5^48 * M 48 < 1344^48 := by
  have hi : (50:ℝ)*5^48*((pair64 48).1:ℝ) < 1344^48*((Nat.factorial 48):ℝ) := by
    exact_mod_cast anchor_integer
  rw [(pair64_correct h 48).1] at hi
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ((Nat.factorial 48):ℝ) by positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hi

theorem uniform_moment {n : ℝ} {M M₀ : ℕ → ℝ} (hn : 64 ≤ n)
    (h : Moments n M) (h0 : Moments 64 M₀) :
    M 48 / (21*n/5)^48 < 1/50 := by
  have u := scaled_antitone h h0 (by norm_num) hn 48
  have v := anchor h0
  have nn : 0 < n := by linarith
  unfold scaled at u
  rw [div_pow,mul_pow]
  have id : M 48 / (21^48*n^48/5^48) = ((5:ℝ)/21)^48 * (M 48/n^48) := by
    rw [div_pow]
    field_simp
    ring
  rw [id]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left u (by positivity)) ?_
  linarith

end OrderWindow
