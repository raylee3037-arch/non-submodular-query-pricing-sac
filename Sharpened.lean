import Boundary

namespace Rise
noncomputable section
open Real
variable {s h b y : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)}

/-- The affine tests only need to be constructed at one height above h.
Interpolating with the zero-cost endpoint then prices every longer move. -/
theorem sharpened_debt (D : Angular T) (R : FirstTests D) (hs : Narrow s) (hs' : s ≤ 1/128)
    (hh : 0 ≤ h) (hy : 0 < y) (hx : y ≤ critical s-h)
    (he : y ≤ 10*s^2) (hr : y ≤ 1/10^17) :
    245/10^49*(critical s-h)*y*densityScale s < debt T h := by
  have h₁ : h ≤ critical s-y := by linarith
  have h₂ : h < critical s := by linarith
  have h₃ : critical s-y < critical s := by linarith
  have h₄ : critical s-(critical s-y) ≤ 1/1000 := by linarith
  have ha := local_diagonal D R hs hs' h₃ h₄ (δ := y/10)
    ⟨by positivity,by linarith⟩ (by linarith) (by linarith)
  have hb := ha.trans_le (debt_chord D hs hh h₁ h₃.le h₂)
  rw [sub_sub_cancel,div_mul_eq_mul_div y,lt_div_iff₀ (sub_pos.mpr h₂)] at hb
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [hb]

def fineWidth (s h : ℝ) := min (critical s-h) (min (10*s^2) (1/10^17))

theorem sharper_jump (D : Angular T) (R : FirstTests D) (hs : Narrow s) (hs' : s ≤ 1/128)
    (hh : 0 ≤ h) (hu : h < critical s) (hb : h < b) :
    245/10^49*(min b (critical s)-h)*(fineWidth s h/s^2) < jump T h b/unitK s := by
  let x := critical s-h
  let l := min b (critical s)-h
  let w := fineWidth s h
  have hx : 0 < x := sub_pos.mpr hu
  have hl : 0 < l := sub_pos.mpr (lt_min hb hu)
  have he := (small_square hs).1
  have hw : 0 < w := lt_min hx (lt_min (by positivity) (by norm_num))
  have hm := sharpened_debt D R hs hs' hh hw (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have h₁ := mul_lt_mul_of_pos_left hm (div_pos hl hx)
  have h₂ := mul_le_mul_of_nonneg_left (density_limits hs).2
    (show 0 ≤ (245:ℝ)/10^49*l*(w/s^2) by positivity)
  rw [lt_div_iff₀ (unit_bounds hs.1).1]
  refine lt_of_le_of_lt h₂ (lt_of_eq_of_lt ?_ (h₁.trans_le (jump_lower D hs hh hb.le hu)))
  change 245/10^49*l*(w/s^2)*(s^2*densityScale s) = l/x*(245/10^49*x*w*densityScale s)
  field_simp [hs.1.ne']

theorem sharp_scale (D : Angular T) (R : FirstTests D) (hs : Narrow s) (hs' : s ≤ 1/128)
    (hh : 0 ≤ h) (hu : h < critical s) (hb : h < b) :
    priceScale s h b/10^60 < jump T h b/unitK s ∧ jump T h b/unitK s ≤ priceScale s h b := by
  refine ⟨lt_of_le_of_lt ?_ (sharper_jump D R hs hs' hh hu hb),
    (div_le_iff₀ (unit_bounds hs.1).1).mpr (scale_upper D hs hh hb.le hu)⟩
  let w := min (critical s-h) (s^2)
  have hw : 0 < w := lt_min (sub_pos.mpr hu) (small_square hs).1
  have h₁ : w ≤ s^2 := min_le_right _ _
  have h₂ : w ≤ critical s-h := min_le_left _ _
  have h₃ : s^2 ≤ 1/16384 := by nlinarith [hs.1]
  have h₄ : w/10^13 ≤ fineWidth s h :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  have hl := sub_pos.mpr (lt_min hb hu)
  rw [scale_on hs hu hb.le]
  change (min b (critical s)-h)*(w/s^2)/10^60 ≤ _
  have ha := div_le_div_of_nonneg_right h₄ (sq_nonneg s)
  rw [div_right_comm w] at ha
  have he := mul_le_mul_of_nonneg_left ha hl.le
  have hm := mul_pos hl (div_pos hw (small_square hs).1)
  linarith only [he,hm]

end
end Rise
