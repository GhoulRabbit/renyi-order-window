import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

open MeasureTheory

/-- The plain tangent estimate in units of the final density. -/
theorem increment {a x y : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    a*y*(x+y)^(a-1) ≤ (x+y)^a - x^a ∧
    (x+y)^a - x^a ≤ y*(x+y)^(a-1) := by
  have ht := hx.trans_le (le_add_of_nonneg_right hy)
  have h1 : x/(x+y) ≤ 1 := by rw [div_le_iff₀ ht]; linarith
  have h2 : 0 < x/(x+y) := div_pos hx ht
  have hi := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x/(x+y) - 1 by linarith) ha.le ha'
  rw [show 1+(x/(x+y)-1) = x/(x+y) by ring,Real.div_rpow hx.le ht.le] at hi
  have hlo := (div_le_iff₀ (Real.rpow_pos_of_pos ht a)).mp hi
  have hh := Real.rpow_le_rpow_of_exponent_ge h2 h1 ha'
  rw [Real.rpow_one, Real.div_rpow hx.le ht.le] at hh
  have hup := (le_div_iff₀ (Real.rpow_pos_of_pos ht a)).mp hh
  rw [Real.rpow_sub_one ht.ne']
  constructor
  · calc
      _ = (x+y)^a - (1+a*(x/(x+y)-1))*(x+y)^a := by field_simp;ring
      _ ≤ _ := sub_le_sub_left hlo _
  · calc
      _ ≤ (x+y)^a - x/(x+y)*(x+y)^a := sub_le_sub_left hup _
      _ = _ := by field_simp;ring

def cost (a g f : ℝ) := f*(g+f)^(a-1)

/-- Uniform scalar comparison in the entropy lemma. -/
theorem point_cost {a t g f : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hg : 0 < g) (hf : 0 ≤ f) :
    a*cost a g f ≤ ((1-t)*g+f)^a - ((1-t)*g)^a ∧
    ((1-t)*g+f)^a - ((1-t)*g)^a ≤ (2:ℝ)^(1-a)*cost a g f := by
  have hp : 0 < (1-t)*g := mul_pos (by linarith) hg
  have hq : 0 < (1-t)*g+f := by positivity
  obtain ⟨hl,hu⟩ := increment ha ha' hp hf
  have hr := sub_nonneg.mpr ha'
  have hgf : 0 < g+f := by positivity
  have r1 := Real.rpow_le_rpow hq.le (show (1-t)*g+f ≤ g+f by nlinarith) hr
  have r2 := Real.rpow_le_rpow hgf.le (show g+f ≤ 2*((1-t)*g+f) by nlinarith) hr
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hq.le] at r2
  unfold cost
  rw [show a-1 = -(1-a) by ring] at hl hu ⊢
  rw [Real.rpow_neg hgf.le]
  rw [Real.rpow_neg hq.le] at hl hu
  constructor
  · apply le_trans _ hl
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq (1-a)) r1
  · apply hu.trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hf
    rw [← div_eq_mul_inv, inv_eq_one_div,div_le_div_iff₀
         (Real.rpow_pos_of_pos hq (1-a)) (Real.rpow_pos_of_pos hgf (1-a)),one_mul]
    exact r2

/-- The raw a-power integral normalized by that of the vacuum. -/
def J {X : Type*} [MeasurableSpace X] (μ : Measure X) (a z : ℝ) (q : X → ℝ) :=
  z * ∫ x, q x ^ a ∂μ

theorem budget_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a t z : ℝ} {g f : X → ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hz : 0 < z)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hg : ∀ x, 0 < g x) (hf : ∀ x, 0 ≤ f x)
    (h0 : Integrable (fun x => ((1-t)*g x)^a) μ)
    (h1 : Integrable (fun x => ((1-t)*g x+f x)^a) μ)
    (hc : Integrable (fun x => cost a (g x) (f x)) μ)
    (hbase : J μ a z (fun x => (1-t)*g x) = (1-t)^a) :
    let I := z * ∫ x, cost a (g x) (f x) ∂μ
    let j := J μ a z (fun x => (1-t)*g x+f x)
    a*I ≤ j-(1-t)^a ∧ j-(1-t)^a ≤ (2:ℝ)^(1-a)*I := by
  dsimp only
  have hlow := integral_mono (hc.const_mul a) (h1.sub h0)
    (fun x => (point_cost ha ha' ht ht' (hg x) (hf x)).1)
  have hhigh := integral_mono (h1.sub h0) (hc.const_mul ((2:ℝ)^(1-a)))
    (fun x => (point_cost ha ha' ht ht' (hg x) (hf x)).2)
  simp only [Pi.sub_apply,integral_sub h1 h0,integral_const_mul] at hlow hhigh
  rw [← hbase]
  unfold J
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlow hz.le]
  · linarith only [mul_le_mul_of_nonneg_left hhigh hz.le]

/-- A lower bound on the normalized excitation cost pays the loss of vacuum mass. -/
theorem absorb_loss {a t j I c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hlt : (1+2*c)*t ≤ I) (hbase : 1-(1-t)^a ≤ a*(1+c)*t)
    (hlo : a*I ≤ j-(1-t)^a) :
    a*c/(1+2*c)*I ≤ j-1 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+2*c)]
  have hh := mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ a*(1+c))
  have hk := mul_le_mul_of_nonneg_left (show a*I - a*(1+c)*t ≤ j-1 by linarith) 
    (by positivity : 0 ≤ 1+2*c)
  linarith

end OrderWindow
