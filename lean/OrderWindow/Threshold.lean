import OrderWindow.Dyadic

noncomputable section
namespace OrderWindow
set_option maxHeartbeats 1000000

def phaseIndex (a d : ℝ) := a*d/(2*(1-a))
def blockIndex (a d : ℝ) := a*d/(1-a)
def rise (a d : ℝ) := d*(2-1/a)/2
def fall (a d : ℝ) := (d-blockIndex a d)/2
def front (a d : ℝ) := (2:ℝ)^rise a d
def back (a d : ℝ) := (2:ℝ)^fall a d
def multiplier (a d : ℝ) := front a d/(front a d-1) + 1/(1-back a d)

theorem double_index (a d : ℝ) : blockIndex a d = 2*phaseIndex a d := by
  unfold blockIndex phaseIndex
  rw [div_mul_eq_div_div]
  ring

theorem diagonal_sign {a : ℝ} (ha : a < 1) (s d : ℝ) :
    a*d/2 - s*(1-a) ≤ 0 ↔ phaseIndex a d ≤ s := by
  unfold phaseIndex
  rw [div_le_iff₀ (by linarith : 0 < 2*(1-a))]
  constructor <;> intro h <;> linarith

theorem low_high_sign {a : ℝ} (ha : a < 1) (s d : ℝ) :
    (a*d - s*(1-a))/2 ≤ 0 ↔ blockIndex a d ≤ s := by
  unfold blockIndex
  rw [div_le_iff₀ (by linarith : 0 < 1-a)]
  constructor <;> intro h <;> linarith

theorem one_mode_low_energy {a : ℝ} (ha : a < 1) :
    phaseIndex a 1 ≤ 1 ↔ a ≤ 2/3 := by
  rw [← diagonal_sign ha]
  constructor <;> intro h <;> linarith

theorem radial_factors {a d : ℝ} (ha : 1/2 < a) (ha' : a < 1) (hd : 0 < d) :
    1 < front a d ∧ 0 < back a d ∧ back a d < 1 ∧
    (front a d)^a * (back a d)^(1-a) = 1 := by
  have h0 : 0 < a := by linarith
  have h1 := sub_pos.mpr ha'
  have hr : 0 < rise a d := by
    have h : 0 < 2-1/a := by
      rw [sub_pos,div_lt_iff₀ h0]
      linarith
    exact div_pos (mul_pos hd h) (by norm_num)
  have hf : fall a d < 0 := by
    have h : d < blockIndex a d := by
      unfold blockIndex
      rw [lt_div_iff₀ h1]
      nlinarith
    unfold fall
    linarith
  have he : rise a d * a + fall a d * (1-a) = 0 := by
    unfold rise fall blockIndex
    field_simp
    ring
  unfold front back
  have l := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hr
  have r := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hf
  rw [Real.rpow_zero] at l r
  refine ⟨l,by positivity,r,?_⟩
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    he,Real.rpow_zero]

/-- For the high-high pair take b = 1; for a mixed pair take b = (1+a)/2. -/
theorem block_endpoint {a d t E S b : ℝ} (ha : 1/2 < a) (ha' : a < 1) (hd : 0 < d)
    (ht : 0 < t) (hE : 0 < E) (hS : 0 < S) (ht1 : t ≤ 1) (htS : t ≤ S)
    (hb : b = 1 ∨ b = (1+a)/2)
    (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j)
    (grow : ∀ j, u j ≤ S^(b/a) * front a d ^ j)
    (decay : ∀ j, u j ≤ (E*t)^((1:ℝ)/2) * back a d ^ j) :
    Summable u ∧ ∑' j, u j ≤ multiplier a d * (S*E^((1-a)/2)) := by
  obtain ⟨hp,hq,hq',he⟩ := radial_factors ha ha' hd
  have h0 : 0 < a := by linarith
  have hc : 0 ≤ (1-a)/2 := by linarith
  have hm : 0 ≤ multiplier a d := by
    unfold multiplier
    have h₁ := sub_pos.mpr hp
    have h₂ := sub_pos.mpr hq'
    positivity
  obtain ⟨hs,h⟩ := sum_at_crossing (A:=S^(b/a)) (B:=(E*t)^((1:ℝ)/2))
    (by positivity) (by positivity) hp hq hq' h0.le ha'.le he u hu grow decay
  refine ⟨hs,h.trans (mul_le_mul_of_nonneg_left ?_ hm)⟩
  rw [← Real.rpow_mul hS.le, div_mul_cancel₀ _ h0.ne',← Real.rpow_mul (mul_pos hE ht).le,
    show (1:ℝ)/2*(1-a) = (1-a)/2 by ring, Real.mul_rpow hE.le ht.le, mul_left_comm,
    mul_comm S]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases hb with rfl | rfl
  · rw [Real.rpow_one]
    exact mul_le_of_le_one_right hS.le (Real.rpow_le_one ht.le ht1 hc)
  calc
    _ ≤ S^((1+a)/2) * S^((1-a)/2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htS hc) (by positivity)
    _ = S := by rw [← Real.rpow_add hS,show (1+a)/2+(1-a)/2 = 1 by ring,Real.rpow_one]

/-- The comparable-shell inequality needs only the endpoint tail bound. -/
theorem phase_shell {a d s R t E S : ℝ} (ha : a < 1) (hs : phaseIndex a d ≤ s)
    (hR : 1 ≤ R) (ht : 0 ≤ t) (hE : 0 ≤ E) (hS : 0 ≤ S) (h : t ≤ E*R^(-s)) :
    R^(a*d/2) * t^(1-a) * S ≤ E^(1-a)*S := by
  have hr : 0 < R := by linarith
  apply mul_le_mul_of_nonneg_right _ hS
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht h (sub_nonneg.mpr ha.le)) (by positivity)) ?_
  rw [Real.mul_rpow hE (by positivity : 0 ≤ R^(-s)),← Real.rpow_mul hr.le,
    mul_left_comm,← Real.rpow_add hr]
  apply mul_le_of_le_one_right (by positivity)
  have hsign := (diagonal_sign ha s d).mpr hs
  simpa using Real.rpow_le_rpow_of_exponent_le hR
    (show a*d/2 + -s*(1-a) ≤ 0 by linarith)

end OrderWindow
