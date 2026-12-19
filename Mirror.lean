import Sharpened

namespace Rise
noncomputable section
open Real MeasureTheory
variable {s p q t u₀ : ℝ} {P : Ledger s}

def lineShortfall (s p q t y : ℝ) := max (t - (p+q*(s^2+y/s))) 0

/-- The angular integral in SAC §5.4, in physical units about the centre -s.
The local x-coordinate is s²+y/s, where y ∈ [-s³,s³]. -/
def MaskOnX (P : Ledger s) :=
  ∀ (p q t : ℝ), P.fed ⟨p,q⟩ →
    P.charge [level t] ≤
      (∫ y in -(s^3)..s^3, lineShortfall s p q t y * density (-s+y)) * log 2

theorem density_continuous : Continuous density := by
  unfold density
  exact continuous_const.div (continuous_const.mul (by unfold invMass;fun_prop))
    (fun x => (mul_pos (by norm_num) (invMass_positive x)).ne')

theorem reflect_interval {f : ℝ → ℝ} (hf : Continuous f) (w : ℝ) :
    (∫ y in -w..w, f y) = ∫ y in (0:ℝ)..w, f (-y)+f y := by
  have hg : Continuous (fun x => f (-x)) := by fun_prop
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

theorem mirror_weight (hs : Narrow s) {y : ℝ} (hy : 0 ≤ y) :
    0 < density (-s+ -y) ∧ density (-s+ -y) ≤ density (-s+y) := by
  have he := hs.1
  have hl : invMass (-s+y) ≤ invMass (-s+ -y) := by
    have hl' : |-s+y| ≤ s+y := abs_le.mpr ⟨by linarith,by linarith⟩
    have hm : invMass (-s+ -y) = invMass (s+y) := by
      unfold invMass
      rw [show -s+ -y = -(s+y) by ring,neg_sq]
    rw [hm]
    exact inv_increases hl'
  exact ⟨one_div_pos.mpr (mul_pos (by norm_num) (invMass_positive _)),
    one_div_le_one_div_of_le (mul_pos (by norm_num) (invMass_positive _))
      (mul_le_mul_of_nonneg_left hl (by norm_num))⟩

theorem mirror_shortfall (hs : Narrow s) (hq : 0 ≤ q) (hu : 0 ≤ u₀)
    (ha : t-p-q*s^2 ≤ u₀) (hb : t-p ≤ 2*u₀) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ s^3) :
    lineShortfall s p q t (-y) * density (-s+ -y) + lineShortfall s p q t y * density (-s+y) ≤
      u₀*(density (-s+ -y)+density (-s+y)) := by
  have hp := hs.1
  have hm := mul_nonneg hq (div_nonneg hy hp.le)
  have he : y/s ≤ s^2 := (div_le_iff₀ hp).mpr (by linarith)
  have hx := mul_le_mul_of_nonneg_left he hq
  have hl : lineShortfall s p q t y ≤ lineShortfall s p q t (-y) := by
    unfold lineShortfall
    apply max_le_max _ le_rfl
    rw [neg_div]
    linarith only [hm]
  have hr : lineShortfall s p q t (-y)+lineShortfall s p q t y ≤ 2*u₀ := by
    simp only [lineShortfall,max_def,neg_div]
    split_ifs <;> linarith
  obtain ⟨hd,hw⟩ := mirror_weight hs hy
  have hh := mul_le_mul_of_nonneg_right hr (add_pos hd (hd.trans_le hw)).le
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hw)]

theorem mirror_cap (hs : Narrow s) (C : MaskOnX P) (hf : P.fed ⟨p,q⟩)
    (hq : 0 ≤ q) (hu : 0 ≤ u₀) (ha : t-p-q*s^2 ≤ u₀) (hb : t-p ≤ 2*u₀) :
    P.charge [level t] ≤ u₀*unitK s := by
  let f := fun y => lineShortfall s p q t y * density (-s+y)
  let g := fun y => density (-s+y)
  have hd := density_continuous
  have hc : Continuous f := by unfold f lineShortfall;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have hm : (∫ y in -(s^3)..s^3, g y) = mass s (s^3) := by
    unfold g
    rw [intervalIntegral.integral_comp_add_left,← mass_reflect, mass,sub_eq_add_neg]
  have he : (∫ y in -(s^3)..s^3, f y) ≤ u₀*mass s (s^3) := by
    rw [← hm,reflect_interval hc,reflect_interval hg,← intervalIntegral.integral_const_mul]
    have h₁ : Continuous (fun y => f (-y)+f y) := by fun_prop
    have h₂ : Continuous (fun y => u₀*(g (-y)+g y)) := by fun_prop
    apply intervalIntegral.integral_mono_on (pow_pos hs.1 3).le
      (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    intro y hy
    exact mirror_shortfall hs hq hu ha hb hy.1 hy.2
  rw [unitK,← mul_assoc]
  exact (C p q t hf).trans (mul_le_mul_of_nonneg_right he (by linarith [log2_range.1]))

theorem middle_slope (_hs : Narrow s) :
    threeHeight s (5/4) 0 = (1-s^2)/(1+s^2) ∧
    endSlope s (5/4) 0 0 = 3/4*((1-s^2)/(1+s^2)) := by
  have hp : 0 < 1+s^2 := by positivity
  have he : threeHeight s (5/4) 0 = (1-s^2)/(1+s^2) := by
    rw [three_height,two_height,retFrac,outFrac,
      show 2+2*s^2 = 2*(1+s^2) by ring]
    field_simp
    ring
  exact ⟨he,by rw [endSlope,he,edgeB];ring⟩

variable {A : Family} [∀ n i, AddCommGroup (A n i)] {T : Terms A s (1/4)}

def VerticalMasks (D : Angular T) := ∀ h, MaskOnX (diagRoute D h).last

theorem middle_upper (D : Angular T) (C : VerticalMasks D) (hs : Narrow s) :
    debt T (5/4)/unitK s < 5/4*s^2 := by
  let U := s^2*(5/4-3/4*s^2)/(1+s^2)
  obtain ⟨hp,he⟩ := small_square hs
  have hd : 0 < 1+s^2 := by positivity
  have hl : 0 ≤ U := div_nonneg (mul_nonneg hp.le (by linarith)) hd.le
  have hu : U < 5/4*s^2 := by unfold U;rw [div_lt_iff₀ hd];nlinarith [sq_pos_of_pos hp]
  obtain ⟨hf,hq⟩ := route_supply hs (diagRoute D (5/4))
    (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
  have h₁ : 1/4-fourHeight s (5/4) 0 0-endSlope s (5/4) 0 0*s^2 ≤ U := by
    rw [height_identity hs,middle_deficit hs,(middle_slope hs).2]
    unfold U
    exact le_of_eq (by ring)
  have h₂ : 1/4-fourHeight s (5/4) 0 0 ≤ 2*U := by
    rw [height_identity hs,middle_deficit hs]
    unfold U
    simp only [mul_zero,add_zero,sub_sub_cancel]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hd]
    linarith
  have h₃ := mirror_cap hs (C _) hf (by linarith) hl h₁ h₂
  rw [← diag_fee D]
  exact ((div_le_iff₀ (unit_bounds hs.1).1).mpr h₃).trans_lt hu

end
end Rise
