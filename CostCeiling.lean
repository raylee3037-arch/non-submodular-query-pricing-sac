import Bridge

/-!
The deficit is an endpoint height in temperature units. A tap costs
at most that height times the angular mass of its remaining support.
-/
namespace Rise
noncomputable section
open Real Slot
variable {s h b p q t : ℝ} {P : Ledger s} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)}

theorem whole_mass (s : ℝ) : localMass s .go (s^2) (s^2) * log 2 = unitK s := by
  unfold localMass originS
  rw [show s*(-1-s^2+s^2) = -s by ring, show s*s^2 = s^3 by ring,mass_reflect]
  rfl

theorem full_cap (C : XCap P) (hs : Narrow s) (hf : P.fed ⟨p,q⟩)
    (hq : 0 ≤ q) (ht : p ≤ t) :
    P.charge [level t] ≤ (t-p)*unitK s := by
  rw [← whole_mass s,← mul_assoc]
  refine C _ _ _ _ hf (small_square hs).1 le_rfl (sub_nonneg.mpr ht) ?_ ?_
  · intro x hx
    change t ≤ p+q*x+(t-p)
    linarith only [mul_nonneg hq hx.1]
  · intro x hx hx'
    exact False.elim (not_lt.mpr hx.2 hx')

theorem local_cap (C : XCap P) (hs : Narrow s) (hf : P.fed ⟨p,q⟩)
    (hq : 1/3 ≤ q) (ht : p < t) :
    P.charge [level t] ≤ (t-p)*min (unitK s) (3/2*s*(t-p)*log 2) := by
  rw [mul_min_of_nonneg _ _ (sub_pos.mpr ht).le]
  refine le_min (full_cap C hs hf (by linarith) ht.le) ?_
  let k := min (s^2) (3/2*(t-p))
  have hk : 0 < k := lt_min (small_square hs).1 (mul_pos (by norm_num) (sub_pos.mpr ht))
  have hk' : k ≤ s^2 := min_le_left _ _
  have hk'' : k ≤ 3/2*(t-p) := min_le_right _ _
  have hd : 0 < t-p := sub_pos.mpr ht
  have hq' : 0 ≤ q := by linarith
  have hz : ∀ x, inside s x → 2*k < x → t ≤ (⟨p,q⟩ : Beam) x := by
    intro x hx hu
    have he : 3/2*(t-p) ≤ s^2 := by
      by_contra! hn
      rw [show k = s^2 from min_eq_left hn.le] at hu
      exact not_lt.mpr hx.2 hu
    rw [show k = 3/2*(t-p) from min_eq_right he] at hu
    change t ≤ p+q*x
    linarith only [mul_le_mul_of_nonneg_right hq hx.1,hu]
  have hy : ∀ x, inside s x → t ≤ (⟨p,q⟩ : Beam) x+(t-p) := by
    intro x hx
    change t ≤ p+q*x+(t-p)
    linarith only [mul_nonneg hq' hx.1]
  apply (C _ _ _ _ hf hk hk' hd.le hy hz).trans
  have he := (localMass_bounds hs .go hk hk.le (by linarith [(small_square hs).2])
    (by linarith [(small_square hs).2]) (x := k)).2
  have hm : localMass s .go k k ≤ 3/2*s*(t-p) := by
    linarith only [he,mul_le_mul_of_nonneg_left hk'' hs.1.le]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hd.le) (by linarith [log2_range.1])

theorem diag_cap (D : Angular T) (h : ℝ) : XCap (diagRoute D h).last :=
  D.cap h 0 0 _ _ (T.at_leaf W 0 0) (T.at_leaf W 0 0)

theorem pass_zero {O : Ledger s} {d : Way} {r : ℝ} (E : Transmits P O d r)
    (hr : 0 ≤ r) (hp : P.fed (level 0)) : O.fed (level 0) := by
  have hx := E (level 0) hp (fun _ _ => by rw [level_eval]; exact hr)
  simpa [level,Beam.flip,Beam.eval] using hx

theorem quarter_limit (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) :
    debt T h ≤ unitK s/4 := by
  rw [← diag_fee D]
  let E := diagRoute D h
  have h₁ : E.root.fed (level 0) := E.root.weaken _ _ E.rootSupply (by simp)
  have h₂ := pass_zero E.gate₁ (by norm_num) h₁
  have h₃ := pass_zero E.gate₂ le_rfl h₂
  have h₄ := pass_zero E.gate₃ hh h₃
  have h₅ := pass_zero E.gate₄ le_rfl h₄
  have hcap := full_cap (diag_cap D h) hs (p := 0) (q := 0) h₅ le_rfl
    (show 0 ≤ (1:ℝ)/4 by norm_num)
  linarith only [hcap]

theorem deficit_pos (hs : Narrow s) (hu : h < critical s) : 0 < endDeficit s h :=
  mul_pos (by linarith [(gain_bounds hs).1]) (sub_pos.mpr hu)

theorem deficit_ceiling (D : Angular T) (hs : Narrow s) (hh : 1 ≤ h) (hu : h < critical s) :
    debt T h ≤ endDeficit s h * min (unitK s) (3/2*s*endDeficit s h*log 2) := by
  obtain ⟨hf,hm⟩ := route_supply hs (diagRoute D h) hh (hu.trans (critical_bounds hs).2).le
    le_rfl (by norm_num) le_rfl (by norm_num)
  have he := local_cap (diag_cap D h) hs hf hm ((height_iff hs).mpr hu)
  rw [show (1:ℝ)/4 - fourHeight s h 0 0 = endDeficit s h by rw [height_identity hs]; ring] at he
  rw [← diag_fee D]
  exact he

theorem middle_deficit (hs : Narrow s) :
    endDeficit s (5/4) = s^2*(2-3/2*s^2)/(1+s^2) := by
  have hm : 0 < 1-6*s^2 := by linarith [(small_square hs).2]
  have hp : 0 < 1+2*s^2 := by positivity
  have hb : 0 < 1+s^2 := by positivity
  have hu : 1-outFrac s = (1+2*s^2)/(2*(1+s^2)) := by
    rw [outFrac,show 2+2*s^2 = 2*(1+s^2) by ring]
    field_simp
    ring
  rw [endDeficit,gainFactor,hu,critical,add_sub_cancel_left,
    show retFrac s = (1-6*s^2)/4 by unfold retFrac; ring,shiftCoeff]
  field_simp [hm.ne',hp.ne',hb.ne']
  ring

theorem deficit_middle_size (hs : Narrow s) :
    s^2 < endDeficit s (5/4) ∧ endDeficit s (5/4) < 2*s^2 := by
  rw [middle_deficit hs]
  have hh := small_square hs
  have he : 0 < 1+s^2 := by positivity
  rw [lt_div_iff₀ he,div_lt_iff₀ he]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh.2 hh.1.le,sq_nonneg (s^2)]

theorem price_middle (D : Angular T) (hs : Narrow s) :
    0 < debt T (5/4) ∧ debt T (5/4) < 2*s^2*unitK s := by
  have hc := (critical_bounds hs).1
  have hd := deficit_pos hs hc
  have hu := deficit_ceiling D hs (by norm_num) hc
  exact ⟨debt_positive D hs (by norm_num) hc, (hu.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le)).trans_lt
      (mul_lt_mul_of_pos_right (deficit_middle_size hs).2 (unit_bounds hs.1).1)⟩

theorem price_wFive {U : Terms A wFiveScale (1/4)} (D : Angular U) :
    0 < U.fee (secondReturn U 3 (5/4)) (1/4) ∧
    U.fee (secondReturn U 3 (5/4)) (1/4) < unitK wFiveScale / 2^79 := by
  have hs : Narrow wFiveScale := by norm_num [Narrow,wFiveScale]
  rw [old_debt U hs (by norm_num)]
  have he : 2*wFiveScale^2 = (1:ℝ)/2^79 := by norm_num [wFiveScale]
  simpa only [he,one_div,inv_mul_eq_div] using price_middle D hs

end
end Rise
