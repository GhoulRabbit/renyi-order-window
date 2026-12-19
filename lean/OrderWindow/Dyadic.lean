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

/-- The rising and falling estimates cross once. -/
theorem split_scale {A B p q : ℝ} (hA : 0 < A)
    (hp : 1 < p) (hq : 0 < q) (hq' : q < 1) :
    ∃ k : ℕ, B*q^k ≤ A*p^k ∧ (∀ n, k = n+1 → A*p^n ≤ B*q^n) := by
  by_cases h : B ≤ A
  · exact ⟨0,by simpa,fun n hn => by omega⟩
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near
    (show 1 ≤ B/A by rw [le_div_iff₀ hA]; linarith)
    (show 1 < p/q by rw [lt_div_iff₀ hq];linarith)
  rw [div_pow, div_le_div_iff₀ (pow_pos hq k) hA] at hk
  rw [div_pow, div_lt_div_iff₀ hA (pow_pos hq (k+1))] at hk'
  refine ⟨k+1, ?_, ?_⟩
  · simpa only [mul_comm] using hk'.le
  · intro n hn
    have : k = n := by omega
    subst n
    simpa only [mul_comm] using hk

theorem weighted_floor {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    min x y ≤ x^a * y^(1-a) := by
  have hb0 := sub_nonneg.mpr hb
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    calc
      x = x^a * x^(1-a) := by rw [← Real.rpow_add hx,add_sub_cancel,Real.rpow_one]
      _ ≤ _ := by gcongr
  · rw [min_eq_right h]
    calc
      y = y^a * y^(1-a) := by rw [← Real.rpow_add hy,add_sub_cancel,Real.rpow_one]
      _ ≤ _ := by gcongr

theorem constant_product {A B p q a : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : 0 < p) (hq : 0 < q) (bal : p^a * q^(1-a) = 1) (j : ℕ) :
    (A*p^j)^a * (B*q^j)^(1-a) = A^a * B^(1-a) := by
  rw [Real.mul_rpow hA.le (pow_pos hp j).le, Real.mul_rpow hB.le (pow_pos hq j).le,
    ← Real.rpow_natCast_mul hp.le, ← Real.rpow_natCast_mul hq.le, mul_comm (j:ℝ) a,
    mul_comm (j:ℝ) (1-a), Real.rpow_mul_natCast hp.le, Real.rpow_mul_natCast hq.le]
  calc
    _ = A^a * B^(1-a) * (p^a * q^(1-a))^j := by rw [mul_pow]; ring
    _ = _ := by rw [bal,one_pow,mul_one]

theorem geometric_head {A p C : ℝ} (hA : 0 < A) (hp : 1 < p) (hc : 0 < C)
    {k : ℕ} (hlast : ∀ j, k = j+1 → A*p^j ≤ C) :
    ∑ j ∈ Finset.range k, A*p^j ≤ p/(p-1)*C := by
  cases k with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have := sub_pos.mpr hp
    positivity
  | succ n =>
    rw [← Finset.mul_sum,geom_sum_eq hp.ne',← mul_div_assoc, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (sub_pos.mpr hp),pow_succ]
    have hu := mul_le_mul_of_nonneg_right (hlast n rfl) (by linarith : 0 ≤ p)
    linarith

theorem geometric_rest {B q C : ℝ} (hB : 0 < B) (hq : 0 < q) (hq' : q < 1)
    {k : ℕ} (hfirst : B*q^k ≤ C) (m : ℕ) :
    ∑ j ∈ Finset.range m, B*q^(k+j) ≤ 1/(1-q)*C := by
  simp_rw [pow_add,← mul_assoc]
  rw [← Finset.mul_sum,geom_sum_eq hq'.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
    ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sub_pos.mpr hq')]
  nlinarith [show 0 < B*q^k*q^m by positivity]

/-- Endpoint summation with a constant uniform over *all* shell counts. -/
theorem sum_at_crossing {A B p q a : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : 1 < p) (hq : 0 < q) (hq' : q < 1) (ha : 0 ≤ a) (hb : a ≤ 1)
    (bal : p^a * q^(1-a) = 1) (u : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (grow : ∀ j, u j ≤ A*p^j) (decay : ∀ j, u j ≤ B*q^j) :
    Summable u ∧ ∑' j, u j ≤ (p/(p-1)+1/(1-q))*(A^a*B^(1-a)) := by
  obtain ⟨k,hk,hk'⟩ := split_scale (B:=B) hA hp hq hq'
  have hp0 : 0 < p := by linarith
  have hj (j : ℕ) : min (A*p^j) (B*q^j) ≤ A^a*B^(1-a) := by
    exact (weighted_floor (mul_pos hA (pow_pos hp0 j)) (mul_pos hB (pow_pos hq j))
      ha hb).trans_eq (constant_product hA hB hp0 hq bal j)
  have he := geometric_head hA hp (C:= A^a*B^(1-a)) (by positivity) (k:=k)
    (fun j eq => (le_min le_rfl (hk' j eq)).trans (hj j))
  have ht := geometric_rest hB hq hq' (C:= A^a*B^(1-a)) (k:=k)
    ((le_min hk le_rfl).trans (hj k))
  have bd (m : ℕ) : ∑ j ∈ Finset.range m, u j ≤
      (p/(p-1)+1/(1-q))*(A^a*B^(1-a)) := by
    refine le_trans (b:=∑ j ∈ Finset.range (k+m), u j) ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => hu j)
    rw [Finset.sum_range_add,add_mul]
    exact add_le_add ((Finset.sum_le_sum (fun j _ => grow j)).trans he)
      ((Finset.sum_le_sum (fun j _ => decay (k+j))).trans (ht m))
  exact ⟨summable_of_sum_range_le hu bd, Real.tsum_le_of_sum_range_le hu bd⟩

end OrderWindow
