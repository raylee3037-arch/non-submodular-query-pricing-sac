import AC3Interval

/-!
For every fixed 0 ≤ h < 5/4, the direct trial eventually applies.
We take limits of the computable bounds only. No continuity of the
unknown functional in the sector parameter is required.
-/
namespace Rise
noncomputable section
open Real Filter Topology
variable {s h : ℝ}

structure Along (f : ℝ → Estimate) : Prop where
  p : ContinuousAt (fun s => (f s).p) 0
  z : ContinuousAt (fun s => (f s).z) 0
  q : ContinuousAt (fun s => (f s).q) 0
  m₁ : ContinuousAt (fun s => (f s).M₁) 0
  m₂ : ContinuousAt (fun s => (f s).M₂) 0
  m₃ : ContinuousAt (fun s => (f s).M₃) 0
  t₂ : ContinuousAt (fun s => (f s).top₂) 0
  t₃ : ContinuousAt (fun s => (f s).top₃) 0
  t₄ : ContinuousAt (fun s => (f s).top₄) 0

theorem plan_cont (h : ℝ) : Along (fun s => costPlan s h) := by
  have hp : ContinuousAt (fun s => inputP s h) 0 := by
    simp only [inputP,lowMix,lowShare,highShare,ret,fwd,bwd]
    fun_prop
  have hz : ContinuousAt (fun s => reserveZ s h) 0 := by
    simp only [reserveZ,lowShare,ret,bwd]
    fun_prop (disch := norm_num)
  have hq : ContinuousAt (fun s => lowMix (ret s) 3 (reserveZ s h)) 0 := by
    simp only [lowMix,lowShare,highShare,ret,bwd]
    fun_prop
  have h₃ : ContinuousAt (fun s => need (ret s) 0 (1/4)) 0 := by
    simp only [need,lowShare,highShare,ret,bwd]
    fun_prop (disch := norm_num)
  have h₂ : ContinuousAt (fun s => need (fwd s) h (need (ret s) 0 (1/4))) 0 := by
    simp only [need,lowShare,highShare,ret,bwd,fwd]
    fun_prop (disch := norm_num)
  refine ⟨hp,hz,hq,?_,h₂,h₃,?_,?_,?_⟩
  · simp only [costPlan,need,lowShare,highShare,ret,bwd,fwd]
    fun_prop (disch := norm_num)
  · simp only [costPlan,highMix,lowShare,highShare,ret,bwd]
    fun_prop
  · simp only [costPlan,highMix,lowMix,lowShare,highShare,ret,bwd,fwd]
    fun_prop
  · simp only [costPlan,highMix,lowShare,highShare,ret,bwd]
    fun_prop

theorem room_neighborhood {f : ℝ → Estimate} (hc : Along f) (hr : room (f 0)) :
    ∀ᶠ s in 𝓝 0, room (f s) := by
  obtain ⟨hp,hz,ht,hq,hm,h₁,h₂,h₃,h₄⟩ := hr
  filter_upwards [tendsto_const_nhds.eventually_lt hc.p.tendsto hp,
    tendsto_const_nhds.eventually_lt hc.z.tendsto hz,
    hc.z.tendsto.eventually_lt tendsto_const_nhds ht,
    hc.z.tendsto.eventually_lt hc.p.tendsto hq,
    hc.p.tendsto.eventually_lt hc.m₃.tendsto hm,
    tendsto_const_nhds.eventually_lt hc.m₁.tendsto h₁,
    hc.t₂.tendsto.eventually_lt hc.m₂.tendsto h₂,
    hc.t₃.tendsto.eventually_lt hc.m₃.tendsto h₃,
    hc.t₄.tendsto.eventually_lt tendsto_const_nhds h₄] with s a b c d i j k l m
  exact ⟨a,b,c,d,i,j,k,l,m⟩

theorem center_data (h : ℝ) :
    costPlan 0 h = ⟨3/8+h/2, (5/4-h)/6, 8-4*h-(5/4-h)/2, 2-h, 1,
      3/4+(5/4-h)/8, 3/4+(5/4-h)/8, (3/4+(5/4-h)/8+h)/2, (3/8+h/2)/4⟩ := by
  norm_num [costPlan,reserveZ,inputP,need,lowMix,highMix,ret,bwd,fwd,lowShare,highShare]
  ring_nf
  simp

theorem eventual_room (hh : 0 ≤ h) (hu : h < 5/4) :
    ∀ᶠ s in 𝓝 0, room (costPlan s h) := by
  apply room_neighborhood (plan_cont h)
  rw [center_data]
  unfold room
  dsimp only
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith⟩

end
end Rise
