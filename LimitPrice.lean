import LimitPlan

/-! Narrow-width price brackets for the real repeated-W return. -/
namespace Rise
noncomputable section
open Real Filter Topology
variable {s h : ℝ}

theorem amp_scale (hs : 0 < s) (l o r w : ℝ) :
    amplitude (s*l) (s*o) (s*r) (s*w) = amplitude l o r w := by
  have hr (a b c d : ℝ) : s*a*(s*b)/(s*c*(s*d)) = a*b/(c*d) := by
    rw [show s*a*(s*b) = s^2*(a*b) by ring,show s*c*(s*d) = s^2*(c*d) by ring]
    exact mul_div_mul_left _ _ (pow_pos hs 2).ne'
  simp only [amplitude,← mul_sub,← mul_add,hr]

def fFactor (s : ℝ) :=
  refUnit (amplitude (-1) 0 1 (s^2)) (1/2) (s+s^3) (s+s^3)
def rFactor (s : ℝ) :=
  refUnit (amplitude (-(4/3)) (-1) 0 (s^2)) (1/4) (s^3) (s/(1-1/4)+s^3)

theorem rates_agree (hs : 0 < s) :
    fFactor s = outward s ∧ rFactor s = returning s (1/4) := by
  have h₁ := amp_scale hs (-1) 0 1 (s^2)
  have h₂ := amp_scale hs (-(4/3)) (-1) 0 (s^2)
  rw [show s*(-(4/3)) = -(s/(1-1/4)) by ring] at h₂
  simp only [mul_neg_one,mul_zero,mul_one,show s*s^2 = s^3 by ring] at h₁ h₂
  unfold fFactor outward rFactor returning
  rw [h₁,h₂]
  exact ⟨rfl,rfl⟩

theorem rates_center : fFactor 0 = log 2 ∧ rFactor 0 = log 2 := by
  norm_num [fFactor,rFactor,refUnit,amplitude,invMass,max_def]

theorem rates_cont : ContinuousAt fFactor 0 ∧ ContinuousAt rFactor 0 := by
  unfold fFactor rFactor
  constructor <;> simp only [refUnit,amplitude,invMass] <;>
    fun_prop (disch := norm_num [max_def])

def directFloor (s h : ℝ) :=
  (costPlan s h).lower (fFactor s) (rFactor s) (log 2)/log 2
def directCeiling (s h : ℝ) := (costPlan s h).upper s

theorem center_cost (h : ℝ) :
    directFloor 0 h = (5/4-h)/16 ∧ directCeiling 0 h = (5/4-h)/8 := by
  rw [directFloor,directCeiling,center_data,rates_center.1,rates_center.2]
  have hl : 0 < log 2 := by linarith [log2_range.1]
  simp only [Estimate.lower,Estimate.upper,lowMix,lowShare,highShare,ret,bwd]
  constructor
  · rw [div_eq_iff hl.ne']
    ring
  · norm_num
    ring

theorem direct_cont (h : ℝ) :
    ContinuousAt (fun s => directFloor s h) 0 ∧ ContinuousAt (fun s => directCeiling s h) 0 := by
  obtain ⟨hp,hz,hq,h₁,h₂,h₃,ht₂,ht₃,ht₄⟩ := plan_cont h
  obtain ⟨hf,hr⟩ := rates_cont
  constructor
  · unfold directFloor Estimate.lower
    fun_prop
  · simp only [directCeiling,Estimate.upper,lowMix,lowShare,highShare,ret,bwd]
    fun_prop

theorem bracket_limits (h : ℝ) :
    Tendsto (fun s => directFloor s h) (𝓝[>] 0) (𝓝 ((5/4-h)/16)) ∧
    Tendsto (fun s => directCeiling s h) (𝓝[>] 0) (𝓝 ((5/4-h)/8)) := by
  rw [← (center_cost h).1,← (center_cost h).2]
  exact ⟨(direct_cont h).1.continuousWithinAt,(direct_cont h).2.continuousWithinAt⟩

theorem narrow_eventually : ∀ᶠ s in 𝓝[>] (0:ℝ), Narrow s :=
  (show ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16)))

/-- The same threshold and bracket work uniformly in the SAC data.
There is no assumption that prices have a limit as s varies. -/
theorem thin_bracket (hh : 0 ≤ h) (hu : h < 5/4) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ {A : Family} [∀ n i, AddCommGroup (A n i)]
      {T : Terms A s (1/4)} (D : Angular T), DirectTrials T D.chains →
        (5/4-h)/16-ε < debt T h/unitK s ∧ debt T h/unitK s < (5/4-h)/8+ε := by
  have h₁ := tendsto_const_nhds.eventually_lt (bracket_limits h).1
    (sub_lt_self ((5/4-h)/16) he)
  have h₂ := (bracket_limits h).2.eventually_lt tendsto_const_nhds
    (show (5/4-h)/8 < (5/4-h)/8+ε by linarith)
  have hr : ∀ᶠ s in 𝓝[>] (0:ℝ), room (costPlan s h) :=
    eventually_nhdsWithin_of_eventually_nhds (eventual_room hh hu)
  filter_upwards [narrow_eventually,hr,h₁,h₂] with s hs hc hl hu'
  intro A inst T D E
  have hx := direct_bounds D E hs hc
  rw [← (rates_agree hs.1).1,← (rates_agree hs.1).2] at hx
  exact ⟨hl.trans_le hx.1,hx.2.trans_lt hu'⟩

theorem vanishes_eventually (hh : 5/4 < h) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ {A : Family} [∀ n i, AddCommGroup (A n i)]
      {T : Terms A s (1/4)}, Angular T → debt T h = 0 := by
  filter_upwards [narrow_eventually, threshold_limit.eventually_lt tendsto_const_nhds hh]
    with s hs hc
  intro A inst T D
  exact debt_free D hs hc.le

end
end Rise
