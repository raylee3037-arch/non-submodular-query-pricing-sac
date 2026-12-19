import Slope

namespace Rise
noncomputable section
open Real
set_option exponentiation.threshold 2048
variable {s h b δ : ℝ} {t : Beam}

def secondFactor := nextFactor firstFactor
def thirdFactor := nextFactor secondFactor
def fourthFactor := nextFactor thirdFactor
def radiusFactor := thirdFactor/512

theorem power_constants :
    firstFactor = 1/2^22 ∧ secondFactor = 1/2^99 ∧ thirdFactor = 1/2^330 ∧
    fourthFactor = 1/2^1023 ∧ radiusFactor = 1/2^339 := by
  norm_num [radiusFactor,fourthFactor,thirdFactor,secondFactor,firstFactor,nextFactor]

theorem radius_bounds : 0 < radiusFactor ∧ radiusFactor < 1/100 := by
  rw [power_constants.2.2.2.2]
  norm_num

theorem fourth_pos : 0 < fourthFactor := by
  rw [power_constants.2.2.2.1]
  positivity

def slope₂ (s b : ℝ) := (b-mixAt s .go 3 3)/edgeB s .back
def slope₃ (s h b : ℝ) := (h-twoHeight s b)/edgeB s .go
def slope₄ (s h b : ℝ) := (0-threeHeight s h b)/edgeB s .back

theorem slope_ranges (hs : Narrow s) (hh : 1 ≤ h) (hu : h ≤ 4/3) (hb : 0 ≤ b) (hb' : b ≤ 1/8) :
    (-5/2 ≤ slope₂ s b ∧ slope₂ s b ≤ -2) ∧
    (0 ≤ slope₃ s h b ∧ slope₃ s h b ≤ 1/3) ∧
    (-1 ≤ slope₄ s h b ∧ slope₄ s h b ≤ -(16/25)) := by
  obtain ⟨hl,hr⟩ := mid_bounds hs hb hb'
  obtain ⟨h₁,h₂,_⟩ := frac_bounds hs
  have hp : 2 ≤ edgeB s .go := by simp [edgeB,sq_nonneg]
  have hp' : 0 < edgeB s .go := by linarith
  have hq : 43/50 ≤ threeHeight s h b := by
    rw [three_height]
    have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ outFrac s by linarith)
    have hn := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-outFrac s by linarith)
    linarith
  have ht := (third_bounds hs hh hu hb hb').2
  unfold slope₂ slope₃ slope₄
  rw [show edgeB s .back = 4/3 from rfl,show mixAt s .go 3 3 = 3 by unfold mixAt;ring,
    le_div_iff₀ hp',div_le_iff₀ hp']
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem reaches_third (hs : Narrow s) (E : Independent s h b 0) (hf : FreshMasks E.root 3)
    (hh : 1 ≤ h) (hu : h ≤ 4/3) (hb : 0 ≤ b) (hb' : b ≤ 1/8) :
    E.third.fed ⟨threeHeight s h b,-slope₃ s h b⟩ ∧
      PriceAt E.third (threeHeight s h b) thirdFactor := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,_⟩ := slope_ranges hs hh hu hb hb'
  have hgo : mixAt s .go 3 3 = 3 := by unfold mixAt; ring
  have hh₁ : E.first.fed ⟨mixAt s .go 3 3,0⟩ := by
    simpa only [sub_self,zero_div] using propagate_line hs E.gate₁ (p := 3) (σ := 0)
      E.rootSupply (by simp) le_rfl
  have hh₂ : E.second.fed ⟨twoHeight s b,-slope₂ s b⟩ := by
    have hx := propagate_line hs E.gate₂ hh₁
      (show slope₂ s b ≤ 0 by linarith)
      (show b ≤ mixAt s .go 3 3 by linarith)
    simpa only [slope₂,twoHeight,← neg_div,neg_sub] using hx
  have hh₃ : E.third.fed ⟨threeHeight s h b,-slope₃ s h b⟩ := by
    have hx := propagate_line hs E.gate₃ hh₂
      (show slope₃ s h b ≤ -slope₂ s b by linarith)
      (show twoHeight s b ≤ h by linarith [(mid_bounds hs hb hb').2])
    simpa only [slope₃,threeHeight,← neg_div,neg_sub] using hx
  have p₁ := equal_gate_power E.link₁ hs hf
  have p₂ : PriceAt E.second (twoHeight s b) secondFactor :=
    step_power E.link₂ hs hh₁ p₁ (by norm_num [firstFactor]) (by norm_num [firstFactor])
      (show |slope₂ s b| ≤ 5/2 by rw [abs_le];constructor <;> linarith)
      (show slope₂ s b+3/10 ≤ 0 by linarith)
  exact ⟨hh₃, step_power E.link₃ hs hh₂ p₂
    (by rw [power_constants.2.1];positivity) (by rw [power_constants.2.1];norm_num)
    (show |slope₃ s h b| ≤ 5/2 by rw [abs_le];constructor <;> linarith)
    (show slope₃ s h b+3/10 ≤ -slope₂ s b by linarith)⟩

theorem independent_power (hs : Narrow s) (E : Independent s h b 0) (hf : FreshMasks E.root 3)
    (hh : 1 ≤ h) (hu : h ≤ 4/3) (hb : 0 ≤ b) (hb' : b ≤ 1/8)
    (hd : 0 < δ) (he : δ ≤ s^2) (hr : δ ≤ radiusFactor)
    (ht : fourHeight s h b 0+δ ≤ 1/4) :
    fourthFactor*δ^2*s*log 2 ≤ E.last.charge [level (1/4)] := by
  obtain ⟨_,⟨_,h₃⟩,h₄,h₅⟩ := slope_ranges hs hh hu hb hb'
  obtain ⟨hf₃,hp₃⟩ := reaches_third hs E hf hh hu hb hb'
  exact step_power_at E.link₄ hs hf₃ hp₃ (by rw [power_constants.2.2.1]; positivity)
    (by rw [power_constants.2.2.1]; norm_num) (m := slope₄ s h b) rfl
    (by rw [abs_le];constructor <;> linarith) (by linarith) hd he hr
    (by norm_num [level]) (by rw [level_eval];exact ht)

variable {A : Family} [∀ n i, AddCommGroup (A n i)] {T : Terms A s (1/4)}

/-- Only the ordinary mask formula on the independent X leaf is added
to the qualitative proof. No charge of an intermediate gate is supplied. -/
def FreshInputs (D : Angular T) := ∀ h b, FreshMasks (D.separate h b).root 3

theorem half_remains (hs : Narrow s) (hh : 1 ≤ h) (hu : h < critical s) :
    fourHeight s h (guardHeight s h) 0 + endDeficit s h/2 ≤ 1/4 := by
  obtain ⟨hl,hr,ha,hb⟩ := frac_bounds hs
  have hp : outFrac s * retFrac s ≤ 1/2 := by
    nlinarith [mul_le_mul hr hb (by linarith) (by norm_num)]
  rw [(guard_data hs hh hu).2.2.2.1]
  linarith only [mul_le_mul_of_nonneg_right hp (deficit_pos hs hu).le]

theorem diagonal_power (D : Angular T) (F : FreshInputs D) (hs : Narrow s)
    (hh : 1 ≤ h) (hu : h < critical s) (hd : 0 < δ) (he : δ ≤ s^2)
    (hr : δ ≤ radiusFactor) (hm : δ ≤ endDeficit s h/2) :
    fourthFactor*δ^2*s*log 2 ≤ 2*debt T h := by
  obtain ⟨hb,hb',_⟩ := guard_data hs hh hu
  exact le_trans (independent_power hs _ (F h _) hh (hu.trans (critical_bounds hs).2).le
    hb.le hb' hd he hr (by linarith only [hm,half_remains hs hh hu]))
    (two_copy_gap D hs hh hu)

end
end Rise
