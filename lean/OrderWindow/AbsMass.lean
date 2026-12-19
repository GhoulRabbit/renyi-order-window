import OrderWindow.Entropy
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace OrderWindow
open MeasureTheory
set_option maxHeartbeats 900000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The first moment lower bound needed to select a shell vector.
    The proof integrates an exact nonnegative quartic. -/
theorem first_moment {r : X → ℝ} (hr : ∀ x, 0 ≤ r x)
    (h1 : Integrable r μ) (h2 : Integrable (fun x => r x ^ 2) μ)
    (h4 : Integrable (fun x => r x ^ 4) μ)
    (hv : 0 < ∫ x, r x ^ 2 ∂μ)
    (hk : (∫ x, r x ^ 4 ∂μ) ≤ 2*(∫ x, r x ^ 2 ∂μ)^2) :
    Real.sqrt ((∫ x, r x ^ 2 ∂μ)/2) ≤ ∫ x, r x ∂μ := by
  let b := Real.sqrt ((∫ x, r x ^ 2 ∂μ)/2)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have he : (∫ x, r x ^ 2 ∂μ) = 2*b^2 := by
    unfold b
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hp (v : ℝ) (h : 0 ≤ v) : 12*b^2*v^2 ≤ v^4 + 16*b^3*v := by
    have hsq : 0 ≤ (v-2*b)^2*v*(v+4*b) := by positivity
    linarith
  have hi := integral_mono (h2.const_mul (12*b^2)) (h4.add (h1.const_mul (16*b^3)))
    (fun x => hp (r x) (hr x))
  simp only [Pi.add_apply, integral_add h4 (h1.const_mul (16*b^3)), integral_const_mul] at hi
  rw [he] at hi hk
  change b ≤ ∫ x, r x ∂μ
  apply le_of_mul_le_mul_left _ (show 0 < 16*b^3 by positivity)
  linarith

/-- When an annular cross term has zero integral, the entire absolute
    integral of that term is available, up to twice the error. -/
theorem zero_sum_gain {v y : X → ℝ} (hv : Integrable v μ) (hy : Integrable y μ)
    (hz : (∫ x, v x ∂μ) = 0) :
    (∫ x, |v x| ∂μ) - 2*(∫ x, |y x| ∂μ) ≤
      ∫ x, (|v x + y x| - (v x + y x)) ∂μ := by
  have p (x : X) : |v x| - 2*|y x| - v x ≤ |v x + y x| - (v x + y x) := by
    have h := abs_add_le (v x + y x) (-y x)
    rw [add_neg_cancel_right, abs_neg] at h
    linarith [le_abs_self (y x)]
  have hi := integral_mono ((hv.abs.sub (hy.abs.const_mul 2)).sub hv)
    ((hv.add hy).abs.sub (hv.add hy)) p
  simp only [Pi.sub_apply, Pi.add_apply] at hi
  have hpint : Integrable (fun a => |v a| - 2*|y a|) μ := hv.abs.sub (hy.abs.const_mul 2)
  rw [integral_sub hpint hv,
    integral_sub hv.abs (hy.abs.const_mul 2),integral_const_mul,hz,sub_zero] at hi
  exact hi

/-- On a region where the vacuum dominates there is no gain at all. -/
theorem outside_gain {v w b : X → ℝ} (hv : Integrable v μ)
    (hw : Integrable w μ) (hb : Integrable b μ) (s : Set X) (hs : MeasurableSet s)
    (hpos : ∀ x, 0 ≤ b x) (hin : ∀ x ∉ s, 0 ≤ b x + v x + w x)
    (hnorm : (∫ x, b x + v x + w x ∂μ) = 1) :
    (∫ x, |b x + v x + w x| ∂μ)-1 ≤
    2*((∫ x in s, |v x| ∂μ)+(∫ x, |w x| ∂μ)) := by
  have p (x : X) : |b x + v x + w x| - (b x + v x + w x) ≤
      2*(s.indicator (fun a => |v a|) x + |w x|) := by
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      have e := abs_add_le (b x + v x) (w x)
      have f := abs_add_le (b x) (v x)
      rw [abs_of_nonneg (hpos x)] at f
      linarith [neg_le_abs (v x),neg_le_abs (w x)]
    · rw [abs_of_nonneg (hin x h),sub_self,Set.indicator_of_not_mem h]
      positivity
  have htot : Integrable (fun x => b x + v x + w x) μ := (hb.add hv).add hw
  have hi := integral_mono (htot.abs.sub htot) (((hv.abs.indicator hs).add hw.abs).const_mul 2) p
  simp only [Pi.sub_apply, Pi.add_apply] at hi
  rw [integral_sub htot.abs htot, hnorm,integral_const_mul,
    integral_add (hv.abs.indicator hs) hw.abs,integral_indicator hs] at hi
  exact hi

/-- Chebyshev at the two cutoffs for a displaced one-photon state. -/
theorem displaced_tail {R r mean prob variance : ℝ}
    (hle : 8 ≤ R) (hmax : 4*r ≤ 5*R) (hmin : 3*R ≤ 4*r)
    (hm : mean = 1+4*r) (hv : variance ≤ 12*r)
    (hcheb : (2*R)^2*prob ≤ variance) :
    R+2*R ≤ mean ∧ mean+2*R ≤ 8*R ∧ prob ≤ 1/2 := by
  refine ⟨by linarith,by linarith,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (2*R)^2 by
    have : 0 < R := by linarith
    positivity)
  nlinarith

end OrderWindow
