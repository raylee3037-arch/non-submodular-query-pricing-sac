import EdgeRates

namespace Rise
noncomputable section
open Real Slot
variable {s h b δ : ℝ}

theorem near_data (hs : Narrow s) (hs' : s ≤ 1/128) (hu : h < critical s)
    (hx : critical s-h ≤ 1/1000) :
    1 ≤ h ∧ 0 ≤ guardHeight s h ∧ guardHeight s h ≤ 1/1000 ∧
    nearSlopes s h (guardHeight s h) ∧
    fourHeight s h (guardHeight s h) 0+(critical s-h)/10 ≤ 1/4 := by
  have he : s^2 ≤ 1/16384 := by nlinarith [hs.1]
  have hh : 1.249 ≤ h := by linarith [(critical_bounds hs).1]
  have ht : h ≤ 1.252 := by
    have hm := mul_le_mul_of_nonneg_left (shift_bounds hs).2.le (sq_nonneg s)
    unfold critical at hu
    linarith
  have hr : 1 ≤ h := by linarith
  obtain ⟨_,hq,hv,hv'⟩ := frac_bounds hs
  have hq' : 0.499 ≤ outFrac s := by
    unfold outFrac
    rw [le_div_iff₀ (by positivity : 0 < 2+2*s^2)]
    linarith
  have hv₀ : 0.2499 ≤ retFrac s := by unfold retFrac; linarith
  have hd := guard_data hs hr hu
  let z := guardHeight s h
  have hb : 0 ≤ z := hd.1.le
  have hb' : z ≤ 1/1000 := by
    have hl := mul_le_mul (gain_bounds hs).2 hx (sub_pos.mpr hu).le (by norm_num : (0:ℝ) ≤ 13/100)
    unfold z guardHeight endDeficit
    rw [div_le_iff₀ (by linarith : 0 < 1-retFrac s)]
    linarith
  refine ⟨hr,hb,hb',?_,?_⟩
  · change nearSlopes s h z
    have hl : 0.749 ≤ twoHeight s z ∧ twoHeight s z ≤ 0.751 := by
      rw [two_height]
      constructor <;> nlinarith
    have hlow : 2 ≤ edgeB s .go := by simp [edgeB,sq_nonneg]
    have hhigh : edgeB s .go ≤ 2.001 := by rw [edgeB];linarith
    have hp : 0 < edgeB s .go := by linarith
    have hz : 0.995 ≤ threeHeight s h z ∧ threeHeight s h z ≤ 1.01 := by
      have h₀ := mul_le_mul (show 0.5 ≤ 1-outFrac s by linarith)
        (show 0.498 ≤ h-twoHeight s z by linarith [hl.2]) (by norm_num) (by linarith)
      have h₁ := mul_le_mul (show 1-outFrac s ≤ 0.501 by linarith)
        (show h-twoHeight s z ≤ 0.503 by linarith [hl.1]) (by linarith [hl.2]) (by norm_num)
      rw [three_height]
      constructor <;> linarith [hl.1,hl.2]
    unfold nearSlopes slope₂ slope₃ slope₄
    rw [show edgeB s .back = 4/3 from rfl,show mixAt s .go 3 3 = 3 by unfold mixAt;ring,
      le_div_iff₀ hp,div_le_iff₀ hp]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [hl.2],by linarith [hl.1]⟩,
      ⟨by linarith [hz.2],by linarith [hz.1]⟩⟩
  · have hl : outFrac s*retFrac s ≤ 1/8 := by
      linarith only [mul_le_mul hq hv' (by linarith) (by norm_num)]
    have hh' := mul_le_mul_of_nonneg_right (gain_bounds hs).1 (sub_pos.mpr hu).le
    have hl' := mul_le_mul_of_nonneg_right hl (deficit_pos hs hu).le
    rw [hd.2.2.2.1]
    unfold endDeficit at *
    linarith only [hh',hl',hu]

def FirstRestriction (E : Independent s h b 0) := ∀ D t, SmallCopy E.link₁ D t

theorem first_line_price (hs : Narrow s) (hs' : s ≤ 1/128) (E : Independent s h b 0)
    (R : FirstRestriction E) (ht : tiny δ) (he : δ ≤ s^2) (hn : nearSlopes s h b) :
    49/50*(dOne δ/2)*(s*(dOne δ/9))*log 2 ≤ E.first.charge [lineOne s b δ] := by
  obtain ⟨ha,hb,hc,hd,_,hh⟩ := steps_small ht
  have hu : |(lineOne s b δ).slope| ≤ 2.25 := by
    simp only [lineOne,beamAt,abs_le]
    constructor <;> linarith [hn.1.1,hn.1.2,ht.2]
  apply fresh_slice E.link₁ R hs hs' (by positivity) (by linarith) (half_pos ha)
  change 3 + dOne δ/2 + 2*(dOne δ/9)*|(lineOne s b δ).slope| ≤ mixAt s .go 3 3 + dOne δ
  rw [show mixAt s .go 3 3 = 3 by unfold mixAt;ring]
  linarith only [mul_le_mul_of_nonneg_left hu ha.le]

theorem installed_lines (hs : Narrow s) (E : Independent s h b 0)
    (hh : 1 ≤ h) (hb : 0 ≤ b) (hb' : b ≤ 1/1000) (hn : nearSlopes s h b) :
    E.first.fed ⟨mixAt s .go 3 3,0⟩ ∧
    E.second.fed ⟨twoHeight s b,-slope₂ s b⟩ ∧
    E.third.fed ⟨threeHeight s h b,-slope₃ s h b⟩ := by
  have hgo : mixAt s .go 3 3 = 3 := by unfold mixAt;ring
  have h₁ : E.first.fed ⟨mixAt s .go 3 3,0⟩ := by
    simpa only [sub_self,zero_div] using propagate_line hs E.gate₁ (p := 3) (σ := 0)
      E.rootSupply (by simp) le_rfl
  have h₂ : E.second.fed ⟨twoHeight s b,-slope₂ s b⟩ := by
    have hx := propagate_line hs E.gate₂ h₁
      (show slope₂ s b ≤ 0 by linarith [hn.1.2])
      (show b ≤ mixAt s .go 3 3 by linarith)
    simpa only [slope₂,twoHeight,← neg_div,neg_sub] using hx
  have h₃ := propagate_line hs E.gate₃ h₂
    (show slope₃ s h b ≤ -slope₂ s b by linarith [hn.1.2,hn.2.1.2])
    (show twoHeight s b ≤ h by linarith [(mid_bounds hs hb (by linarith)).2])
  refine ⟨h₁,h₂,?_⟩
  simpa only [slope₃,threeHeight,← neg_div,neg_sub] using h₃

theorem toll_cap {d : Way} {a k ρ v : ℝ} (hs : Narrow s)
    (h₁ : sliceError d k ρ ≤ a) (h₂ : 0 < k) (h₃ : 0 < v) :
    sliceToll s d k ρ v ≤ a*v*(s*k)*log 2 := by
  have hp := hs.1
  have hl : 0 < log 2 := by linarith [log2_range.1]
  unfold sliceToll
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ h₃.le) (by positivity)) hl.le

theorem remaining_price (hs : Narrow s) (ht : tiny δ) :
    49/10^46*δ^2*densityScale s +
      (sliceToll s .back (dOne δ*5/22) (0.115*dTwo δ) (dOne δ) +
       sliceToll s .go (dTwo δ*10/39) (0.68*dThree δ) (dTwo δ) +
       sliceToll s .back (dThree δ*25/24) (0.35*δ) (dThree δ)) <
      49/50*(dOne δ/2)*(s*(dOne δ/9))*log 2 := by
  obtain ⟨ha,_,hb,_,hc,_⟩ := steps_small ht
  have h₂ := toll_cap hs (error_two ht) (by positivity) ha
  have h₃ := toll_cap hs (error_three ht) (by positivity) hb
  have h₄ := toll_cap hs (error_four ht) (by positivity) hc
  refine lt_of_le_of_lt (add_le_add_right (add_le_add (add_le_add h₂ h₃) h₄) _) ?_
  have hx := mul_pos (pow_pos ht.1 2) (density_pos hs)
  unfold dOne dTwo dThree densityScale at *
  linarith only [hx]

theorem local_payment (hs : Narrow s) (hs' : s ≤ 1/128) (E : Independent s h b 0)
    (R : FirstRestriction E) (hh : 1 ≤ h) (hb : 0 ≤ b) (hb' : b ≤ 1/1000)
    (ht : tiny δ) (he : δ ≤ s^2) (hn : nearSlopes s h b)
    (hδ : fourHeight s h b 0+δ ≤ 1/4) :
    49/10^46*δ^2*densityScale s < E.last.charge [level (1/4)] := by
  obtain ⟨h₁,h₂,h₃⟩ := installed_lines hs E hh hb hb' hn
  have h₀ := first_line_price hs hs' E R ht he hn
  have hL := feasible_step E.link₂ hs hs' h₁ (second_ok hs ht he hn)
  have hM := feasible_step E.link₃ hs hs' h₂ (third_ok hs ht he hn)
  have hR := feasible_step E.link₄ hs hs' h₃ (fourth_ok hs ht he hn hδ)
  linarith only [remaining_price hs ht,h₀,hL,hM,hR]

variable {A : Family} [∀ n i, AddCommGroup (A n i)] {T : Terms A s (1/4)}

def FirstTests (D : Angular T) := ∀ h b, FirstRestriction (D.separate h b)

theorem local_diagonal (D : Angular T) (R : FirstTests D) (hs : Narrow s) (hs' : s ≤ 1/128)
    (hu : h < critical s) (hx : critical s-h ≤ 1/1000)
    (ht : tiny δ) (he : δ ≤ s^2) (hd : δ ≤ (critical s-h)/10) :
    245/10^47*δ^2*densityScale s < debt T h := by
  obtain ⟨hh,hb,hb',hn,hg⟩ := near_data hs hs' hu hx
  have h₁ := local_payment hs hs' (D.separate _ _) (R _ _) hh hb hb' ht he hn (by linarith only [hd,hg])
  linarith only [h₁,two_copy_gap D hs hh hu]

theorem boundary_refined (D : Angular T) (R : FirstTests D) (hs : Narrow s) (he : s^2 ≤ 1/10^18) :
    245/10^47*s^2 < debt T (5/4)/unitK s ∧ debt T (5/4)/unitK s < 2*s^2 := by
  have hs' : s ≤ 1/128 := by nlinarith
  have hl := (critical_bounds hs).1
  have hp := (small_square hs).1
  have hx : 16*s^2 ≤ critical s-5/4 ∧ critical s-5/4 ≤ 17*s^2 := by
    rw [critical,add_sub_cancel_left]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left (shift_bounds hs).1.le hp.le,
      mul_le_mul_of_nonneg_left (shift_bounds hs).2.le hp.le]
  have hu := local_diagonal D R hs hs' hl (by linarith [hx.2]) ⟨hp,he⟩ le_rfl (by linarith [hx.1])
  have hk := (unit_bounds hs.1).1
  rw [lt_div_iff₀ hk,div_lt_iff₀ hk]
  have hm := mul_le_mul_of_nonneg_left (density_limits hs).2
    (show 0 ≤ (2:ℝ)/10^45*s^2 by positivity)
  exact ⟨by linarith only [hu,hm],(price_middle D hs).2⟩

theorem W5_amount {U : Terms A wFiveScale (1/4)} (D : Angular U) (R : FirstTests D) :
    2/10^69 < U.fee (secondReturn U 3 (5/4)) (1/4) / unitK wFiveScale ∧
    U.fee (secondReturn U 3 (5/4)) (1/4) / unitK wFiveScale < 1/2^79 := by
  have hs : Narrow wFiveScale := by norm_num [Narrow,wFiveScale]
  have hh := boundary_refined D R hs (by norm_num [wFiveScale])
  rw [old_debt U hs (by norm_num)]
  exact ⟨lt_trans (by norm_num [wFiveScale]) hh.1,hh.2.trans_eq (by norm_num [wFiveScale])⟩

end
end Rise
