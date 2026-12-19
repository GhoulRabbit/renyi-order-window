import OrderWindow.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
open Real
namespace OrderWindow
set_option maxHeartbeats 1200000

theorem angle_estimate (x : ℝ) (h : 0 < x) (hx : x ≤ 66/1000) :
    x < (1001/1000) * sin x := by
  have ha := abs_le.mp (Real.sin_bound (x:=x)
    (by rw [abs_of_pos h];linarith))
  rw [abs_of_pos h] at ha
  have hb : x^2 ≤ ((66:ℝ)/1000)^2 := by gcongr
  have hc : x^3 ≤ ((66:ℝ)/1000)^3 := by gcongr
  linarith [ha.1,mul_le_mul_of_nonneg_right hb h.le,mul_le_mul_of_nonneg_right hc h.le]

theorem sine_ratio : π/(48*sin (π/48)) < 1001/1000 := by
  have hπ := Real.pi_pos
  have hu := angle_estimate (π/48) (by positivity) (by linarith [Real.pi_lt_d2])
  rw [div_lt_iff₀ (by linarith : 0 < 48 * sin (π/48))]
  linarith

/-- From the Cauchy estimate and the moment recurrence to the strict upper bound. -/
theorem high_norm {n N : ℝ} {M M₀ : ℕ → ℝ} (hn : 64 ≤ n)
    (h : Moments n M) (h0 : Moments 64 M₀)
    (hcs : 4*N^2 ≤ (21*n/5) * (π/(48*sin (π/48))) *
       (1 + M 48 / (21*n/5)^48)) :
    N < 26/25 * √n := by
  have he := uniform_moment hn h h0
  have nn : 0 < n := by linarith
  have hm := scaled_nonneg h nn 48
  unfold scaled at hm
  have hm0 : 0 ≤ M 48 :=
    by simpa using (le_div_iff₀ (pow_pos nn 48)).mp hm
  have hh : 0 ≤ 1 + M 48 / (21*n/5)^48 :=
    add_nonneg zero_le_one (div_nonneg hm0 (pow_nonneg (by linarith) 48))
  have hs := mul_le_mul (mul_le_mul_of_nonneg_left sine_ratio.le
      (show 0 ≤ 21*n/5 by positivity)) (add_le_add (le_refl (1:ℝ)) he.le) hh (by positivity)
  have hsq : (26/25 * √n)^2 = (26/25)^2 * n := by rw [mul_pow,Real.sq_sqrt nn.le]
  have hlt : N^2 < (26/25 * √n)^2 := by linarith only [hcs,hs,hsq,nn]
  apply lt_of_not_ge
  intro hng
  have hh' : (26/25 * √n)^2 ≤ N^2 := by gcongr
  exact (not_le.mpr hlt) hh'

/-- Tenth powers turn the Stirling coefficient into a rational comparison. -/
theorem stirling_constant :
    (26:ℝ)/25 < √(2*π)*(2/7:ℝ)^((7:ℝ)/10) := by
  have he : (√(2*π)*(2/7:ℝ)^((7:ℝ)/10))^10 = (2*π)^5 * (2/7)^7 := by
    rw [mul_pow, show (√(2*π))^10 = ((√(2*π))^2)^5 by rw [← pow_mul],
        Real.sq_sqrt (by positivity),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2/7),
        show (7:ℝ)/10 * (↑(10:ℕ):ℝ) = (↑(7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hl : (26/25:ℝ)^10 < (2*π)^5 * (2/7)^7 := by
    calc
      _ < (2*(157/50:ℝ))^5 * (2/7)^7 := by norm_num
      _ ≤ _ := by
        have : (157:ℝ)/50 ≤ π := by linarith [Real.pi_gt_d2]
        gcongr
  rw [← he] at hl
  apply lt_of_not_ge
  intro hg
  exact (not_le.mpr hl) (by gcongr)

theorem high_comparator {n N B : ℝ} {M M₀ : ℕ → ℝ} (hn : 64 ≤ n)
    (h : Moments n M) (h0 : Moments 64 M₀)
    (hcs : 4*N^2 ≤ (21*n/5) * (π/(48*sin (π/48))) *
       (1 + M 48 / (21*n/5)^48))
    (hg : √(2*π*n) * (2/7:ℝ)^((7:ℝ)/10) ≤ B) : N < B := by
  have nn : 0 < n := by linarith
  apply lt_of_lt_of_le (high_norm hn h h0 hcs)
  apply le_trans _ hg
  rw [Real.sqrt_mul (by positivity), mul_right_comm (√(2*π))]
  exact mul_le_mul_of_nonneg_right stirling_constant.le (Real.sqrt_nonneg _)

end OrderWindow
