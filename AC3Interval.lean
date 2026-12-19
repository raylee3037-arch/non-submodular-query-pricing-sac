import Estimate

namespace Rise
noncomputable section
open Real
variable {s h : ℝ}
variable {A : Family} [∀ n i, AddCommGroup (A n i)] {T : Terms A s (1/4)}
variable {C : ChainRules (s^3)}

def inputP (s h : ℝ) := lowMix (fwd s) (lowMix (ret s) 3 0) h
def reserveZ (s h : ℝ) := (1/4-lowShare (ret s)*inputP s h)/(1-lowShare (ret s))
def costPlan (s h : ℝ) : Estimate :=
  let p := inputP s h
  let z := reserveZ s h
  let q := lowMix (ret s) 3 z
  let m₃ := need (ret s) 0 (1/4)
  let m₂ := need (fwd s) h m₃
  let m₁ := need (ret s) z m₂
  ⟨p,z,m₁,m₂,m₃,q, highMix (ret s) 3 z, highMix (fwd s) q h, highMix (ret s) p 0⟩

def room (L : Estimate) :=
  0 < L.p ∧ 0 < L.z ∧ L.z < 3 ∧ L.z < L.p ∧ L.p < L.M₃ ∧ 3 < L.M₁ ∧
  L.top₂ < L.M₂ ∧ L.top₃ < L.M₃ ∧ L.top₄ < 1/4

theorem lower_under_peak (G : SectorGate) (a b : ℝ) : lowMix G a b ≤ highMix G a b :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem share_valid {G : SectorGate} (hg : Legal G) :
    0 < lowShare G ∧ 0 < highShare G ∧ lowShare G < 1 := by
  obtain ⟨_,he,_,_,hl,hr,_⟩ := hg
  unfold lowShare highShare
  exact ⟨by linarith,by linarith,by linarith⟩

theorem cost_plan_ok (hs : Narrow s) (hr : room (costPlan s h)) :
    Admissible s h (costPlan s h) := by
  obtain ⟨_,_,_,hG,hB⟩ := layout_narrow hs
  change Legal (ret s) at hB
  obtain ⟨h₁,h₂,h₃⟩ := share_valid hB
  obtain ⟨h₄,h₅,_⟩ := share_valid hG
  obtain ⟨hp,hz,hz',hzp,hm,h₀,hk₂,hk₃,hk₄⟩ := hr
  have hq : (costPlan s h).q ≤ (costPlan s h).top₂ := lower_under_peak _ _ _
  refine ⟨hp.le,hz.le,hz'.le,hm.le,le_rfl,le_rfl,h₀,hq.trans hk₂.le,(hp.trans hm).le,
    need_ok h₁ h₂ _ _,need_ok h₄ h₅ _ _,need_ok h₁ h₂ _ _,?_,le_rfl,le_rfl,le_rfl,hk₂,hk₃,hk₄⟩
  change 1/4 ≤ lowMix (ret s) (inputP s h) (reserveZ s h)
  rw [low_when_left hB.2.1.le (show reserveZ s h ≤ inputP s h from hzp.le)]
  have he : (1-lowShare (ret s))*reserveZ s h = 1/4-lowShare (ret s)*inputP s h :=
    mul_div_cancel₀ _ (sub_pos.mpr h₃).ne'
  linarith only [he]

/-- This family of experiments uses the same change-of-variables rules
at each ceiling and guard. -/
def DirectTrials (T : Terms A s (1/4)) (C : ChainRules (s^3)) :=
  ∀ h p M b, Trial T C h p M b

theorem direct_bounds (D : Angular T) (E : DirectTrials T D.chains)
    (hs : Narrow s) (hr : room (costPlan s h)) :
    (costPlan s h).lower (outward s) (returning s (1/4)) (log 2)/log 2 ≤
      debt T h/unitK s ∧ debt T h/unitK s ≤ (costPlan s h).upper s :=
  relative_estimate (L := costPlan s h) (E _ _ _ _) hs (cost_plan_ok hs hr) (debt_nonneg D h)

def actualPlan := costPlan (1/128) (5/8)

set_option maxHeartbeats 2500000 in
theorem actual_room : room actualPlan := by
  norm_num [room,actualPlan,costPlan,reserveZ,inputP,need,lowMix,highMix,
    ret,bwd,fwd,lowShare,highShare,min_def,max_def]

set_option maxHeartbeats 2500000 in
theorem actual_interval :
    0.03690393 * log 2 <
      actualPlan.lower (outward (1/128)) (returning (1/128) (1/4)) (log 2) ∧
    actualPlan.upper (1/128) < 0.07822417 := by
  norm_num [Estimate.lower,Estimate.upper,actualPlan,costPlan,reserveZ,inputP,need,lowMix,highMix,
    ret,bwd,fwd,lowShare,highShare,min_def,max_def]
  linarith only [ac_out,ac_back,Real.log_two_lt_d9]

theorem ac3_tighter {U : Terms A (1/128) (1/4)} (D : Angular U)
    (E : DirectTrials U D.chains) :
    0.03690393 < jump U (5/8) (21/8)/unitK (1/128) ∧
    jump U (5/8) (21/8)/unitK (1/128) < 0.07822417 := by
  have hs : Narrow (1/128) := by norm_num [Narrow]
  have hh : critical (1/128) ≤ 21/8 := by linarith [(critical_bounds hs).2]
  have hb := direct_bounds D E hs (h := 5/8) actual_room
  rw [jump,debt_free D hs hh,sub_zero]
  have hl := (lt_div_iff₀ (show 0 < log 2 by linarith [log2_range.1])).mpr actual_interval.1
  exact ⟨hl.trans_le hb.1,hb.2.trans_lt actual_interval.2⟩

end
end Rise
