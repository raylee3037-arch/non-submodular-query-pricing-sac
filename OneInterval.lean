import Mirror

/-!
The exact projection of the two *restricted* OneGate rules onto the
observed price. The functions used for the converse below are witnesses
to the strength of those rules alone, not realizations of a SAC cone.
-/
namespace Rise
noncomputable section
open Real MeasureTheory

def rightMax (s : ℝ) := 1/2+s^2
def oneOsc (s : ℝ) := log (rightMax s / leftMin s)
def rateLo (s : ℝ) := mass s (s^3)*max (log 2-oneOsc s) 0
def rateHi (s : ℝ) := mass 0 (s^3)*log 2
def AllOsc (s σ : ℝ) :=
  EveryShare (fwd s) (fun l => EveryShare (fwd s) (fun r =>
    log (l/r) ≤ σ ∧ log ((1-l)/(1-r)) ≤ σ))

variable {s σ : ℝ}

theorem share_endpoints (hs : Narrow s) :
    0 < leftMin s ∧ leftMin s < rightMax s ∧ 1-leftMin s = rightMax s ∧
      1-rightMax s = leftMin s := by
  unfold leftMin rightMax
  obtain ⟨hp,he⟩ := small_square hs
  exact ⟨by linarith,by linarith,by ring,by ring⟩

theorem oscillation_exact (hs : Narrow s) : AllOsc s σ ↔ oneOsc s ≤ σ := by
  obtain ⟨hp,he,h₁,h₂⟩ := share_endpoints hs
  constructor
  · intro ht
    have ha : 0 ≤ (fwd s).e := by unfold fwd;dsimp;positivity
    have hx := ht (rightMax s) (1-(fwd s).e) (0-(fwd s).e) (by linarith) (by linarith)
      ⟨le_rfl,by linarith⟩ ⟨le_rfl,by linarith⟩ (by
        simp only [band,rightMax,fwd];constructor <;> nlinarith [sq_nonneg s])
    exact (hx (leftMin s) (1+(fwd s).e) (0+(fwd s).e) hp.le (by linarith)
      ⟨by linarith,le_rfl⟩ ⟨by linarith,le_rfl⟩ (by
        simp only [band,leftMin,fwd];constructor <;> nlinarith [sq_nonneg s])).1
  · intro ht l x y hl hu hx hy hz r a b hr hv ha hb hc
    obtain ⟨h₃,h₄⟩ := share_bounds (fwd s) l x y hl hu hx hy hz
    obtain ⟨h₅,h₆⟩ := share_bounds (fwd s) r a b hr hv ha hb hc
    have hbr {p q : ℝ} (hp' : 0 < p) (hp'' : p ≤ rightMax s)
        (hq : leftMin s ≤ q) : log (p/q) ≤ σ := by
      refine le_trans (log_le_log (div_pos hp' (hp.trans_le hq)) ?_) ht
      exact div_le_div₀ (hp.trans he).le hp'' hp hq
    simp only [fwd] at h₃ h₄ h₅ h₆
    unfold leftMin rightMax at *
    constructor <;> apply hbr <;> linarith

theorem symmetric_rate (s : ℝ) :
    ((1/2) / mass (-s) (s^3) + (1-1/2) / mass s (s^3))⁻¹ = mass s (s^3) := by
  rw [mass_reflect, ← add_div]
  norm_num

theorem one_interval (hs : Narrow s) (G : OneGate s) :
    leftMin s*rateLo s ≤ oneJump G ∧ oneJump G ≤ leftMin s*rateHi s := by
  have H := G.field _ _ (single_legal hs) (share_endpoints hs).1
    (fun _ _ => gate_cover (single_legal hs)) ((oscillation_exact hs).mpr le_rfl)
  rw [symmetric_rate] at H
  simpa only [rateLo,rateHi,oneJump,mul_assoc] using H

theorem forward_middle (s : ℝ) {P : ℝ → Prop} (hp : EveryShare (fwd s) P) :
    P (1/2) := by
  have he : 0 ≤ (fwd s).e := by unfold fwd;dsimp;positivity
  exact hp _ 1 0 (by norm_num) (by norm_num) ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ (by
      have hm : (fwd s).m = 1/2 := rfl
      unfold band
      constructor <;> linarith)

/-- Witnesses for the two displayed rules. -/
def rateModel (hs : Narrow s) (c : ℝ) (lo : rateLo s ≤ c) (hi : c ≤ rateHi s) : OneGate s where
  cost a b t := max (t-(a+b)/2) 0 * c
  propagate a b t _ hp := by
    have hh : t ≤ 1/2*a+(1-1/2)*b := forward_middle s hp
    rw [max_eq_right (by linarith : t-(a+b)/2 ≤ 0),zero_mul]
  field t σ _ ht _ hb := by
    have he := (oscillation_exact hs).mp hb
    have hm := mass_positive (c := s) (pow_pos hs.1 3)
    have hl : mass s (s^3)*max (log 2-σ) 0 ≤ c :=
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left he _) le_rfl) hm.le).trans lo
    rw [symmetric_rate,zero_add,zero_div,sub_zero,max_eq_left ht.le,mul_assoc,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hl ht.le,mul_le_mul_of_nonneg_left hi ht.le⟩

theorem allowed_one_jump (hs : Narrow s) (z : ℝ) :
    (∃ G : OneGate s, oneJump G = z) ↔ leftMin s*rateLo s ≤ z ∧ z ≤ leftMin s*rateHi s := by
  constructor
  · rintro ⟨G,rfl⟩
    exact one_interval hs G
  · rintro ⟨hl,hu⟩
    have ht := (share_endpoints hs).1
    have ha := (le_div_iff₀ ht).mpr (show rateLo s*leftMin s ≤ z by rwa [mul_comm])
    have hb := (div_le_iff₀ ht).mpr (show z ≤ rateHi s*leftMin s by rwa [mul_comm])
    refine ⟨rateModel hs _ ha hb,?_⟩
    simp only [oneJump, rateModel, zero_add, zero_div, sub_zero,max_eq_left ht.le]
    exact mul_div_cancel₀ _ ht.ne'

theorem side_mass (hs : Narrow s) : mass s (s^3) ≤ mass 0 (s^3) := by
  have hp := hs.1
  have he : s^3 ≤ s-s^3 := by nlinarith [mul_le_mul_of_nonneg_left (small_square hs).2 hp.le]
  have hw := pow_pos hp 3
  have hi : mass s (s^3) ≤ ∫ _ in (s-s^3)..(s+s^3), density (s^3) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (density_continuous.intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) (invMass_positive _))
    exact mul_le_mul_of_nonneg_left (inv_increases (by
      rw [abs_of_pos hw];exact he.trans hx.1)) (by norm_num)
  refine hi.trans (le_trans (le_of_eq ?_) (mass_bounds (c := 0) hw).1)
  rw [intervalIntegral.integral_const,smul_eq_mul,abs_zero,zero_add,density]
  ring

theorem different_rates (hs : Narrow s) : rateLo s < rateHi s := by
  obtain ⟨hp,he,_⟩ := share_endpoints hs
  have hσ : 0 < oneOsc s := log_pos ((one_lt_div hp).mpr he)
  have hlog : 0 < log 2 := by linarith [log2_range.1]
  unfold rateLo rateHi
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (side_mass hs) hlog.le)
  exact mul_lt_mul_of_pos_left (max_lt (by linarith) hlog) (mass_positive (pow_pos hs.1 3))

theorem one_underdetermined (hs : Narrow s) :
    ∃ G G' : OneGate s, oneJump G < oneJump G' := by
  have h := mul_lt_mul_of_pos_left (different_rates hs) (share_endpoints hs).1
  obtain ⟨G,h₁⟩ := (allowed_one_jump hs _).mpr ⟨le_rfl,h.le⟩
  obtain ⟨G',h₂⟩ := (allowed_one_jump hs _).mpr ⟨h.le,le_rfl⟩
  exact ⟨G,G',h₁.trans_lt (h.trans_eq h₂.symm)⟩

theorem tight_mass_factor (hs : Narrow s) :
    invMass (|s|+s^3) ≤ 1+8/5*s^2 := by
  have hp := hs.1
  obtain ⟨hq,hb⟩ := small_square hs
  have hu : |s|+s^3 ≤ (101/100)*s := by
    rw [abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hb hp.le]
  refine (inv_increases (y := (101/100)*s)
    (by rw [abs_of_nonneg (by positivity : 0 ≤ |s|+s^3)]; exact hu)).trans
    ((mass_bound _).trans ?_)
  unfold upperMassFactor
  nlinarith [mul_le_mul_of_nonneg_left hb hq.le]

theorem half_gap (hs : Narrow s) (G : OneGate s) :
    1/2-4*s^2 < oneJump G/unitK s ∧ oneJump G/unitK s < 1/2-s^2/5 := by
  obtain ⟨ht,hh,_⟩ := share_endpoints hs
  obtain ⟨ho,hu⟩ := one_interval hs G
  have hm := mass_positive (c := s) (pow_pos hs.1 3)
  have hK := (unit_bounds hs.1).1
  have he := (small_square hs).1
  have hlog : 2/3 < log 2 := by linarith [log_two_gt_d9]
  rw [lt_div_iff₀ hK,div_lt_iff₀ hK]
  constructor
  · have hr : oneOsc s ≤ 2*s^2/leftMin s :=
      (log_le_sub_one_of_pos (div_pos (ht.trans hh) ht)).trans_eq (by
        rw [div_sub_one ht.ne',show rightMax s-leftMin s = 2*s^2 by unfold rightMax leftMin;ring])
    have hw := (le_div_iff₀ ht).mp hr
    have hmain : (1/2-4*s^2)*log 2 < leftMin s*max (log 2-oneOsc s) 0 := by
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)
      unfold leftMin at *
      nlinarith [mul_lt_mul_of_pos_left hlog he]
    exact lt_of_lt_of_le (by
      unfold rateLo unitK
      linarith only [mul_lt_mul_of_pos_left hmain hm]) ho
  · have h₁ := (div_le_iff₀ (invMass_positive _)).mp
      (mass_bounds (c := s) (pow_pos hs.1 3)).1
    have h₂ : mass 0 (s^3) ≤ (1+8/5*s^2)*mass s (s^3) := by
      linarith only [h₁,mul_le_mul_of_nonneg_left (tight_mass_factor hs) hm.le,
        (mass_bounds (c := 0) (pow_pos hs.1 3)).2]
    have h₃ : leftMin s*(1+8/5*s^2) < 1/2-s^2/5 := by
      unfold leftMin
      nlinarith [mul_pos he he]
    refine lt_of_le_of_lt hu ?_
    unfold rateHi unitK
    rw [← mul_assoc, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by linarith)
    exact (mul_le_mul_of_nonneg_left h₂ ht.le).trans_lt
      (by rw [← mul_assoc];exact mul_lt_mul_of_pos_right h₃ hm)

theorem single_strong (hs : Narrow s) (G : OneGate s) :
    Result (singleBill G) (unitK s) (unitK s) (oneJump G) (31/64*unitK s) ∧
    oneJump G/unitK s < 1/2 := by
  obtain ⟨hl,hu⟩ := half_gap hs G
  obtain ⟨he,hb⟩ := small_square hs
  have hk := (unit_bounds hs.1).1
  refine ⟨conclude ?_ (by positivity) ((lt_div_iff₀ hk).mp (by linarith)),by linarith⟩
  rw [single_table hs G]
  exact tariff_inputs _ _ _

end
end Rise
