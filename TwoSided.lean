import ChainPower

/-!
Uniform two-sided scale. Convexity moves the local estimate to every
admissible starting height and also handles partial bridges.
-/
namespace Rise
noncomputable section
open Real
set_option exponentiation.threshold 2048

variable {s h b x y a l : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)}

def densityScale (s : ℝ) := s*log 2
def uniformFactor : ℝ := fourthFactor*radiusFactor/2048

theorem uniform_factor : uniformFactor = 1/2^1373 := by
  rw [uniformFactor,power_constants.2.2.2.2,power_constants.2.2.2.1]
  norm_num

theorem uniform_positive : 0 < uniformFactor :=
  div_pos (mul_pos fourth_pos radius_bounds.1) (by norm_num)

theorem density_pos (hs : Narrow s) : 0 < densityScale s :=
  mul_pos hs.1 (by linarith [log2_range.1])

theorem density_limits (hs : Narrow s) :
    s^2*densityScale s/2 ≤ unitK s ∧ unitK s ≤ s^2*densityScale s := by
  have he := small_square hs
  have hl : 0 < log 2 := by linarith [log2_range.1]
  have hm := localMass_bounds hs .go he.1 he.1.le (by linarith [he.2])
    (by linarith [he.2]) (x := s^2)
  rw [← whole_mass s]
  unfold densityScale
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hm.1 hl.le]
  · linarith only [mul_le_mul_of_nonneg_right hm.2 hl.le]

theorem small_square_price (D : Angular T) (F : FreshInputs D) (hs : Narrow s)
    (hy : 0 < y) (he : y ≤ s^2) (hr : y ≤ radiusFactor) :
    (fourthFactor/2048)*y^2*densityScale s ≤ debt T (critical s-y) := by
  have hh : 1 ≤ critical s-y := by linarith [(small_square hs).2,(critical_bounds hs).1]
  have h' : y/32 ≤ endDeficit s (critical s-y)/2 := by
    rw [endDeficit,sub_sub_cancel]
    linarith only [mul_le_mul_of_nonneg_right (gain_bounds hs).1 hy.le,hy]
  have h₁ := diagonal_power D F hs hh (by linarith) (δ := y/32) (by positivity) (by linarith)
    (by linarith) h'
  unfold densityScale
  linarith only [h₁]

theorem uniform_debt_lower (D : Angular T) (F : FreshInputs D) (hs : Narrow s)
    (hh : 0 ≤ h) (hu : h < critical s) :
    uniformFactor*(critical s-h)*min (critical s-h) (s^2)*densityScale s ≤ debt T h := by
  let w := min (critical s-h) (s^2)
  let y := radiusFactor*w
  have hw : 0 < w := lt_min (sub_pos.mpr hu) (small_square hs).1
  have hw₁ : w ≤ critical s-h := min_le_left _ _
  have hw₂ : w ≤ s^2 := min_le_right _ _
  have hy : 0 < y := mul_pos radius_bounds.1 hw
  have hy₁ : y ≤ w := mul_le_of_le_one_left hw.le (by linarith [radius_bounds.2])
  have hy₂ : y ≤ radiusFactor :=
    mul_le_of_le_one_right radius_bounds.1.le (by linarith [(small_square hs).2])
  have hc : h ≤ critical s-y := by linarith
  have hd := (small_square_price D F hs hy (hy₁.trans hw₂) hy₂).trans
    (debt_chord D hs hh hc (by linarith) hu)
  rw [sub_sub_cancel, div_mul_eq_mul_div y,le_div_iff₀ (sub_pos.mpr hu)] at hd
  apply le_of_mul_le_mul_left _ hy
  have ha : y*(uniformFactor*(critical s-h)*min (critical s-h) (s^2)*densityScale s) =
      (fourthFactor/2048)*y^2*densityScale s*(critical s-h) := by
    unfold y w uniformFactor
    ring
  rw [ha]
  exact hd

theorem difference_at_chord (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h)
    (hb : h ≤ b) (hu : h < critical s) :
    jump T h b = jump T h (min b (critical s)) ∧
    jump T h b ≤ (min b (critical s)-h)*unitK s := by
  have he : jump T h b = jump T h (min b (critical s)) := by
    rcases le_total b (critical s) with hl|hl
    · rw [min_eq_left hl]
    · rw [min_eq_right hl,jump,jump,debt_free D hs hl,debt_free D hs le_rfl]
  exact ⟨he, he.trans_le ((jump_upper D hh (le_min hb hu.le)).trans (min_le_right _ _))⟩

theorem chord_upper (D : Angular T) (ha : 0 ≤ a) (hl : a < h) (hb : h ≤ b) :
    (h-a)*jump T h b ≤ (b-h)*debt T a := by
  have hd : 0 < b-a := by linarith
  let u' := (b-h)/(b-a)
  let v' := (h-a)/(b-a)
  have h₁ : 0 ≤ u' := div_nonneg (sub_nonneg.mpr hb) hd.le
  have h₂ : 0 ≤ v' := div_nonneg (sub_pos.mpr hl).le hd.le
  have h₃ : u'+v' = 1 := by unfold u' v';rw [← add_div,sub_add_sub_cancel,div_self hd.ne']
  have h₄ : u'*a+v'*b = h := by
    unfold u' v'
    field_simp
    ring
  have hc := debt_convex D ha (by linarith : 0 ≤ b) h₁ h₂ h₃
  rw [h₄] at hc
  unfold u' v' at hc
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hd] at hc
  unfold jump
  linarith only [hc,mul_nonneg (sub_nonneg.mpr hb) (debt_nonneg D h)]

theorem near_price_cap (D : Angular T) (hs : Narrow s) (hx : 0 < x)
    (he : x ≤ s^2) : debt T (critical s-2*x) ≤ x^2*densityScale s/8 := by
  have hh : 1 ≤ critical s-2*x := by linarith [(small_square hs).2,(critical_bounds hs).1]
  have hp : critical s-2*x < critical s := by linarith
  have hd := deficit_pos hs hp
  have h₁ : endDeficit s (critical s-2*x) ≤ 13/50*x := by
    rw [endDeficit,sub_sub_cancel]
    linarith only [mul_le_mul_of_nonneg_right (gain_bounds hs).2 hx.le]
  have h₂ : 3/2*endDeficit s (critical s-2*x)^2 ≤ x^2/8 := by
    nlinarith [pow_le_pow_left₀ hd.le h₁ 2,sq_nonneg x]
  have hc := (deficit_ceiling D hs hh hp).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (density_pos hs).le
  unfold densityScale at *
  linarith only [hc,h₃]

theorem near_jump_cap (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) (hb : h ≤ b)
    (hu : h < critical s) (he : critical s-h ≤ s^2) :
    jump T h b ≤ (min b (critical s)-h)*(critical s-h)*densityScale s/8 := by
  let x := critical s-h
  let z := min b (critical s)
  have hx : 0 < x := sub_pos.mpr hu
  have hy : 0 ≤ critical s-2*x := by
    unfold x; linarith [(small_square hs).2,(critical_bounds hs).1]
  have hz : h ≤ z := le_min hb hu.le
  have h₁ := chord_upper D hy (show critical s-2*x < h by unfold x;linarith) hz
  rw [show h-(critical s-2*x) = x by unfold x; ring] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (near_price_cap D hs hx he) (sub_nonneg.mpr hz))
  rw [(difference_at_chord D hs hh hb hu).1]
  apply le_of_mul_le_mul_left _ hx
  exact h₂.trans_eq (by unfold x z; ring)

end
end Rise
