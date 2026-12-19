import TwoSided

/-!
All bridges, all heights including equality, in units K.
-/
namespace Rise
noncomputable section
open Real
variable {s h b : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)}

/-- A formula involving only the data, independent of all price functionals. -/
def priceScale (s h b : ℝ) :=
  max 0 (min b (critical s)-h) * min 1 (max 0 (critical s-h)/s^2)

theorem scale_on (hs : Narrow s) (hh : h < critical s) (hb : h ≤ b) :
    priceScale s h b = (min b (critical s)-h)*(min (critical s-h) (s^2)/s^2) := by
  have he := (small_square hs).1
  rw [priceScale,max_eq_right (sub_nonneg.mpr (le_min hb hh.le)),max_eq_right (sub_pos.mpr hh).le]
  rcases le_total (critical s-h) (s^2) with h₁|h₁
  · rw [min_eq_left h₁,min_eq_right ((div_le_one he).mpr h₁)]
  · rw [min_eq_right h₁,div_self he.ne', min_eq_left ((one_le_div he).mpr h₁)]

theorem scale_off (hh : critical s ≤ h) (b : ℝ) : priceScale s h b = 0 := by
  rw [priceScale,max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hh)),zero_mul]

theorem scale_lower (D : Angular T) (F : FreshInputs D) (hs : Narrow s) (hh : 0 ≤ h)
    (hb : h ≤ b) (hu : h < critical s) :
    uniformFactor*priceScale s h b*unitK s ≤ jump T h b := by
  let x := critical s-h
  let l := min b (critical s)-h
  let w := min x (s^2)
  have hx : 0 < x := sub_pos.mpr hu
  have hl : 0 ≤ l := sub_nonneg.mpr (le_min hb hu.le)
  have hw : 0 < w := lt_min hx (small_square hs).1
  have he := (small_square hs).1
  have hf := uniform_positive
  have h₁ := mul_le_mul_of_nonneg_left (uniform_debt_lower D F hs hh hu) (div_nonneg hl hx.le)
  have h₂ := mul_le_mul_of_nonneg_left (density_limits hs).2
    (show 0 ≤ uniformFactor*(l*(w/s^2)) by positivity)
  rw [scale_on hs hu hb]
  refine h₂.trans (le_trans (le_of_eq ?_) (h₁.trans (jump_lower D hs hh hb hu)))
  change uniformFactor*(l*(w/s^2))*(s^2*densityScale s) =
    l/x*(uniformFactor*x*w*densityScale s)
  field_simp [hs.1.ne']

theorem scale_upper (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h)
    (hb : h ≤ b) (hu : h < critical s) :
    jump T h b ≤ priceScale s h b*unitK s := by
  rw [scale_on hs hu hb]
  have he := (small_square hs).1
  have hl : 0 ≤ min b (critical s)-h := sub_nonneg.mpr (le_min hb hu.le)
  have hx := sub_pos.mpr hu
  rcases le_total (s^2) (critical s-h) with hw|hw
  · rw [min_eq_right hw,div_self he.ne',mul_one]
    exact (difference_at_chord D hs hh hb hu).2
  rw [min_eq_left hw]
  have hk : s^2*densityScale s/8 ≤ unitK s := by
    linarith only [(density_limits hs).1,mul_pos he (density_pos hs)]
  refine (near_jump_cap D hs hh hb hu hw).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hk (mul_nonneg hl (div_pos hx he).le)))
  field_simp [hs.1.ne']

theorem amount (D : Angular T) (F : FreshInputs D) (hs : Narrow s) (hh : 0 ≤ h)
    (hb : h ≤ b) :
    (1/2^1373)*priceScale s h b ≤ jump T h b / unitK s ∧
      jump T h b / unitK s ≤ priceScale s h b := by
  have hk := (unit_bounds hs.1).1
  rcases lt_or_ge h (critical s) with hu|hu
  · rw [← uniform_factor, le_div_iff₀ hk,div_le_iff₀ hk]
    exact ⟨scale_lower D F hs hh hb hu,scale_upper D hs hh hb hu⟩
  · rw [scale_off hu,((jump_iff D hs hh hb).2.mpr (Or.inr hu)),zero_div,mul_zero]
    exact ⟨le_rfl,le_rfl⟩

theorem full_bridge_scale (hs : Narrow s) (hu : h < critical s) (hb : critical s ≤ b) :
    priceScale s h b =
      if s^2 ≤ critical s-h then critical s-h else (critical s-h)^2/s^2 := by
  rw [scale_on hs hu (hu.le.trans hb),min_eq_right hb]
  split
  · next he => rw [min_eq_right he, div_self (small_square hs).1.ne',mul_one]
  · next he => rw [min_eq_left (not_le.mp he).le];ring

theorem quadratic_window (D : Angular T) (F : FreshInputs D) (hs : Narrow s)
    (hu : h < critical s) (hw : critical s-h < s^2) (hb : critical s ≤ b) :
    (1/2^1373)*((critical s-h)^2/s^2) ≤ jump T h b/unitK s ∧
      jump T h b/unitK s ≤ (critical s-h)^2/s^2 := by
  have hh : 0 ≤ h := by linarith [(small_square hs).2,(critical_bounds hs).1]
  have ha := amount D F hs hh (hu.le.trans hb)
  rwa [full_bridge_scale hs hu hb, ite_eq_right (not_le.mpr hw)] at ha

theorem boundary_width (D : Angular T) (F : FreshInputs D) (hs : Narrow s) :
    (1/2^1373)*(16*s^2) < debt T (5/4) / unitK s ∧ debt T (5/4) / unitK s < 2*s^2 := by
  have hu := (critical_bounds hs).1
  have hp := (small_square hs).1
  have hl : 16*s^2 < critical s-5/4 := by
    rw [critical,add_sub_cancel_left]
    linarith only [mul_lt_mul_of_pos_right (shift_bounds hs).1 hp]
  have ha := (amount D F hs (h := 5/4) (by norm_num) hu.le).1
  rw [full_bridge_scale hs hu le_rfl, ite_eq_left (by linarith),jump,debt_free D hs le_rfl,sub_zero] at ha
  exact ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left hl (by positivity)) ha,
    (div_lt_iff₀ (unit_bounds hs.1).1).mpr (price_middle D hs).2⟩

variable {P : Type} [Lattice P] {B : Fold P (unitK s)}

theorem amount_on_ports (D : Angular T) (F : FreshInputs D) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level} (hz : a ≤ z) :
    let q := quote (bridgeBill T (asSite W (L := queryFee s) rfl) a z)
    (1/2^1373)*priceScale s a z ≤ (q.late-q.early)/unitK s ∧
      (q.late-q.early)/unitK s ≤ priceScale s a z := by
  dsimp only
  rw [(bridge_critical D hs W hz).2.2.1]
  exact amount D F hs a.property.1 hz

end
end Rise
