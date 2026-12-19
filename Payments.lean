import Mirror
import Angles

namespace Rise
noncomputable section
open Real
variable {s h : ℝ}

def turnPitch (s h : ℝ) :=
  min ((h-twoHeight s 0)/2) ((h-twoHeight s 0)/edgeB s .go)

def apex (s h : ℝ) := twoHeight s 0+turnPitch s h*edgeC s
def lineGap (s h : ℝ) := 1/4-retFrac s*apex s h
def meanCeiling (s h : ℝ) :=
  max 0 (max (lineGap s h-3/4*apex s h*s^2) (lineGap s h/2))

theorem pitch_bounds (hs : Narrow s) (hh : 0 ≤ h) (hu : h ≤ 4/3) :
    -2/5 ≤ turnPitch s h ∧ turnPitch s h ≤ 2/5 ∧
    0 < apex s h ∧ (0-apex s h)/edgeB s .back ≤ -turnPitch s h := by
  have h₂ : 18/25 ≤ twoHeight s 0 ∧ twoHeight s 0 ≤ 3/4 := by
    rw [two_height]
    have hf := frac_bounds hs
    constructor <;> linarith [hf.2.2.1,hf.2.2.2]
  have he : 2 ≤ edgeB s .go := by simp [edgeB,sq_nonneg]
  have hl : -2/5 ≤ turnPitch s h := by
    unfold turnPitch
    rw [le_min_iff,le_div_iff₀ (show 0 < edgeB s .go by linarith)]
    constructor <;> linarith [h₂.2]
  have hr : turnPitch s h ≤ 2/5 :=
    (min_le_left _ _).trans (by linarith [h₂.1])
  have hc : 1 ≤ edgeC s := (edge_bounds hs .go).2.2.1
  have hb : edgeC s ≤ 129/128 := (edge_bounds hs .go).2.2.2.1
  refine ⟨hl,hr,?_,?_⟩
  · unfold apex
    have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ edgeC s by linarith)
    linarith [h₂.1]
  · rw [apex,edgeB]
    have hm := mul_le_mul_of_nonneg_right hr (show 0 ≤ 4/3-edgeC s by linarith)
    linarith [h₂.1]

theorem pitch_right (hs : Narrow s) {y : ℝ} (hy : inside s y) :
    (⟨twoHeight s 0,turnPitch s h⟩ : Beam) (edgeY s .go y) ≤ h := by
  have hb : 2 ≤ edgeY s .go y := by
    simp only [edgeY,edgeB]
    unfold inside spanS at hy
    linarith [hy.2]
  have hu : edgeY s .go y ≤ edgeB s .go := by simp only [edgeY];linarith [hy.1]
  have hk : 0 < edgeB s .go := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/3) (edge_bounds hs .go).1
  change twoHeight s 0+turnPitch s h*edgeY s .go y ≤ h
  rcases le_total (turnPitch s h) 0 with hn|hn
  · have hl : turnPitch s h ≤ (h-twoHeight s 0)/2 := min_le_left _ _
    linarith only [hl,mul_le_mul_of_nonpos_left hb hn]
  · have hl : turnPitch s h ≤ (h-twoHeight s 0)/edgeB s .go := min_le_right _ _
    linarith only [(le_div_iff₀ hk).mp hl,mul_le_mul_of_nonneg_left hu hn]

theorem last_line (hs : Narrow s) (E : Route s h 0 0) (hh : 0 ≤ h) (hu : h ≤ 4/3) :
    E.last.fed ⟨retFrac s*apex s h,3/4*apex s h⟩ := by
  obtain ⟨_,hr,ha,hsl⟩ := pitch_bounds hs hh hu
  have h₁ : E.first.fed ⟨mixAt s .go 3 3,0⟩ := by
    simpa only [sub_self,zero_div] using propagate_line hs E.gate₁ (p := 3) (σ := 0)
      E.rootSupply (by simp) le_rfl
  have hf : mixAt s .go 3 3 = 3 := by unfold mixAt; ring
  have h₂ : E.second.fed ⟨twoHeight s 0,(mixAt s .go 3 3-0)/edgeB s .back⟩ :=
    propagate_line hs E.gate₂ h₁ (by rw [hf,edgeB];linarith)
      (show 0 ≤ mixAt s .go 3 3 by linarith)
  have hL : E.second.fed ⟨twoHeight s 0,turnPitch s h⟩ := by
    apply E.second.weaken _ _ h₂
    intro x hx
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ hx.1
    change turnPitch s h ≤ (mixAt s .go 3 3-0)/edgeB s .back
    rw [hf,edgeB]
    linarith
  have h₃ : E.third.fed ⟨apex s h,-turnPitch s h⟩ :=
    E.gate₃ _ hL (fun _ => pitch_right hs)
  have ht := propagate_line hs E.gate₄ h₃ hsl (show 0 ≤ apex s h from ha.le)
  rw [mixAt,(portions s).2,mul_zero,add_zero,edgeB,sub_zero,
    show apex s h/(4/3) = 3/4*apex s h by ring] at ht
  exact ht

variable {A : Family} [∀ n i, AddCommGroup (A n i)] {T : Terms A s (1/4)}

theorem vertical_upper (D : Angular T) (C : VerticalMasks D) (hs : Narrow s)
    (hh : 0 ≤ h) (hu : h ≤ 4/3) :
    debt T h /unitK s ≤ meanCeiling s h := by
  have he := last_line hs (diagRoute D h) hh hu
  have hp := (pitch_bounds hs hh hu).2.2.1
  rw [← diag_fee D,div_le_iff₀ (unit_bounds hs.1).1]
  apply mirror_cap hs (C _) he (by positivity) (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · have h₀ : lineGap s h/2 ≤ meanCeiling s h :=
      (le_max_right _ _).trans (le_max_right _ _)
    change lineGap s h ≤ 2*meanCeiling s h
    linarith only [h₀]

theorem actual_ceiling :
    meanCeiling (1/128) (5/8) = 2751161053211/35184372088832 := by
  norm_num [meanCeiling,lineGap,apex,turnPitch,edgeB,edgeC,two_height,
    retFrac,min_def,max_def]

theorem actual_payment {U : Terms A (1/128) (1/4)} (D : Angular U)
    (E : DirectTrials U D.chains) (C : VerticalMasks D) :
    0.03690393 < jump U (5/8) (21/8)/unitK (1/128) ∧
    jump U (5/8) (21/8)/unitK (1/128) < 0.07819271 := by
  have hs : Narrow (1/128) := by norm_num [Narrow]
  have hh : critical (1/128) ≤ 21/8 := by linarith [(critical_bounds hs).2]
  refine ⟨(ac3_tighter D E).1,?_⟩
  rw [jump,debt_free D hs hh,sub_zero]
  exact lt_of_le_of_lt (vertical_upper D C hs (by norm_num) (by norm_num)) (by
    rw [actual_ceiling]; norm_num)

theorem grid_payment {U : Terms A wFiveScale (1/4)} (D : Angular U) (R : FirstTests D)
    (C : VerticalMasks D) :
    (32/10^70) < U.fee (secondReturn U 3 (5/4)) (1/4) / unitK wFiveScale ∧
    U.fee (secondReturn U 3 (5/4)) (1/4) / unitK wFiveScale < 1034/10^27 := by
  have hs : Narrow wFiveScale := by norm_num [Narrow,wFiveScale]
  have hh := (critical_bounds hs).1
  have hp := sharper_jump D R hs (by norm_num [wFiveScale])
    (by norm_num : (0:ℝ) ≤ 5/4) hh hh
  rw [jump,debt_free D hs le_rfl,sub_zero] at hp
  rw [old_debt U hs (by norm_num)]
  refine ⟨lt_trans ?_ hp,(middle_upper D C hs).trans (by norm_num [wFiveScale])⟩
  unfold fineWidth
  rw [critical_examples.2.2]
  norm_num [wFiveScale,min_def]

end
end Rise
