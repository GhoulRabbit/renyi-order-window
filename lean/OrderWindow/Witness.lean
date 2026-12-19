import OrderWindow.Threshold
import OrderWindow.AbsMass

noncomputable section
namespace OrderWindow
set_option maxHeartbeats 800000

/-- Choose m = d/2 for a product number vector or m = d for an
    excited pair. The entropy cost l decays in both cases. -/
theorem witness_exponent {a m : ℝ} (ha : 1/2 < a) (ha' : a < 1) (hm : 0 < m) :
    -blockIndex a m * a + m*(1-a) = -m*(2*a-1)/(1-a) ∧
    -m*(2*a-1)/(1-a) < 0 := by
  have he : 0 < 1-a := by linarith
  have hp : 0 < 2*a-1 := by linarith
  constructor
  · unfold blockIndex
    field_simp
    ring
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp) he

/-- The variable z is the slowly growing multiplier in the paper. -/
theorem cost_decay_identity {a R m z h l : ℝ} (ha : 1/2 < a) (ha' : a < 1)
    (hR : 0 < R) (hm : 0 < m) (hz : 0 < z)
    (hh : h = R^(-blockIndex a m)*z) (hl : l = h^a * R^(m*(1-a))) :
    l = z^a * R^(-m*(2*a-1)/(1-a)) := by
  rw [hl,hh, Real.mul_rpow (by positivity) hz.le, ← Real.rpow_mul hR.le,
    mul_comm _ (z^a), mul_assoc, ← Real.rpow_add hR, (witness_exponent ha ha' hm).1]

/-- The product gain divided by its entropy cost is the square of
    the analogous excited-pair quotient with the same m. -/
theorem witness_gain {a m z R h l : ℝ} (ha' : a < 1) (hR : 0 < R)
    (hz : 0 < z) (hh : h = R^(-blockIndex a m)*z)
    (hl : l = h^a * R^(m*(1-a))) :
    h * R^m / l = z^(1-a) := by
  have hp : 0 < h := by rw [hh]; positivity
  have el : 0 < l := by rw [hl]; positivity
  have ne := (sub_pos.mpr ha').ne'
  have e : -blockIndex a m * (1-a) + m*a = 0 := by
    unfold blockIndex
    field_simp
    ring
  calc
    _ = h^(1-a) * R^(m*a) := by
      apply (div_eq_iff el.ne').2
      rw [hl,mul_mul_mul_comm,← Real.rpow_add hp,← Real.rpow_add hR,
        sub_add_cancel, Real.rpow_one, show m*a + m*(1-a) = m by ring]
    _ = _ := by
      rw [hh,Real.mul_rpow (by positivity) hz.le,← Real.rpow_mul hR.le,
        mul_comm _ (z^(1-a)),mul_assoc,← Real.rpow_add hR,e,Real.rpow_zero,mul_one]

theorem pair_gain {a m z R h l : ℝ} (ha' : a < 1) (hR : 0 < R)
    (hz : 0 < z) (hh : h = R^(-blockIndex a m)*z)
    (hl : l = h^a * R^(m*(1-a))) :
    Real.sqrt (l*h) * R^(m/2) / l = z^((1-a)/2) := by
  have hp : 0 < h := by rw [hh]; positivity
  have el : 0 < l := by rw [hl]; positivity
  have e := witness_gain ha' hR hz hh hl
  rw [show (1-a)/2 = (1-a)*(1/2) by ring,Real.rpow_mul hz.le,← e,
    ← Real.sqrt_eq_rpow,show m/2 = m*(1/2) by ring,Real.rpow_mul hR.le,
    ← Real.sqrt_eq_rpow,← Real.sqrt_mul (by positivity)]
  have eq : h*R^m/l = (l*h*R^m)/l^2 := by field_simp; ring
  rw [eq, Real.sqrt_div (by positivity),Real.sqrt_sq el.le]

/-- Even the strong high-state cost goes to zero if w/R^s does. -/
theorem capped_budget {Q w z : ℝ} (hq : 0 < Q) (hw : 0 < w)
    (hc : z ≤ Real.sqrt (Q / w)) :
    z/Q*w ≤ Real.sqrt (w/Q) := by
  calc
    _ ≤ Real.sqrt (Q/w)/Q*w :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hq.le) hw.le
    _ = _ := by
      rw [Real.sqrt_div hq.le,Real.sqrt_div hw.le]
      have hw' := Real.sqrt_pos.2 hw
      have hq' := Real.sqrt_pos.2 hq
      field_simp
      rw [mul_right_comm _ w,←mul_assoc (Real.sqrt w),←sq,←sq,Real.sq_sqrt hq.le,Real.sq_sqrt hw.le,mul_comm]

end OrderWindow
