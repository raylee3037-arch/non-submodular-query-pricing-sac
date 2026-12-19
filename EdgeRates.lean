import Ray

/-! A fixed choice of widths and affine probes close to the second-return
threshold. All terminating decimals in this file are exact rationals. -/
namespace Rise
noncomputable section
open Real
variable {s h b r p δ σ m k ρ Δ β a c : ℝ} {t : Beam} {d : Way}

def beamAt (p m Δ β : ℝ) : Beam := ⟨p+Δ,m+β⟩

theorem ray_ok (hs : Narrow s) (hm : m = (r-p)/edgeB s d)
    (hk : 0 < k) (hd : 0 < Δ) (ha : k ≤ ρ) (hr : ρ ≤ s^2)
    (hl : sliceError d k ρ ≤ 1) (hβ : 0 ≤ β)
    (hw : Δ ≤ 2*k*(σ-(m+β))) (hy : |m+β| ≤ a) (hz : |m+β+t.slope| ≤ c)
    (h₁ : 2*ρ*a ≤ β*edgeB s d) (h₂ : mixAt s d p r+Δ+β*(129/128)+2*ρ*c ≤ t.base) :
    feasible s d r ⟨p,σ⟩ (beamAt p m Δ β) t k ρ Δ := by
  have hb : 0 < ρ := hk.trans_le ha
  have he := mul_pos (by norm_num : (0:ℝ) < 2) hb
  have hv : m+β ≤ σ := by
    by_contra! hh
    have hn := mul_neg_of_pos_of_neg (show 0 < 2*k by positivity) (sub_neg.mpr hh)
    linarith
  have h₃ : p+m*edgeB s d = r := by rw [hm]; exact segment_right hs _ _ _
  have h₄ : p+m*edgeC s = mixAt s d p r := by rw [hm]; exact segment_out _ _ _ _
  refine ⟨hk,ha,hr,hd,hl,le_rfl,hv,?_,?_,?_⟩
  · simp only [beamAt]
    linarith only [hw]
  · simp only [beamAt,Beam.eval]
    linarith only [hd,h₁,h₃,mul_le_mul_of_nonneg_left hy he.le]
  · simp only [beamAt,Beam.eval]
    linarith only [h₂,h₄,mul_le_mul_of_nonneg_left hz he.le,
      mul_le_mul_of_nonneg_left (edge_bounds hs d).2.2.2.1 hβ]

def tiny (δ : ℝ) := 0 < δ ∧ δ ≤ 1/10^18
def dThree (δ : ℝ) := δ/10^15
def dTwo (δ : ℝ) := 0.00006*dThree δ
def dOne (δ : ℝ) := 0.024*dTwo δ

def lineOne (s b δ : ℝ) :=
  beamAt (mixAt s .go 3 3) (slope₂ s b) (dOne δ) (0.4*dTwo δ)
def lineTwo (s h b δ : ℝ) :=
  beamAt (twoHeight s b) (slope₃ s h b) (dTwo δ) (0.2*dThree δ)
def lineThree (s h b δ : ℝ) :=
  beamAt (threeHeight s h b) (slope₄ s h b) (dThree δ) (0.42*δ)

def nearSlopes (s h b : ℝ) :=
  (-2.25 ≤ slope₂ s b ∧ slope₂ s b ≤ -2.24) ∧
  (0.24 ≤ slope₃ s h b ∧ slope₃ s h b ≤ 0.255) ∧
  (-0.76 ≤ slope₄ s h b ∧ slope₄ s h b ≤ -0.745)

theorem error_two (ht : tiny δ) :
    sliceError .back (dOne δ*5/22) (0.115*dTwo δ) ≤ 0.15811 := by
  obtain ⟨hp,hu⟩ := ht
  simp only [sliceError,aspect,dOne,dTwo,dThree]
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu hp.le]

theorem error_three (ht : tiny δ) :
    sliceError .go (dTwo δ*10/39) (0.68*dThree δ) ≤ 0.00002489 := by
  obtain ⟨hp,hu⟩ := ht
  simp only [sliceError,aspect,dTwo,dThree]
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu hp.le]

theorem error_four (ht : tiny δ) :
    sliceError .back (dThree δ*25/24) (0.35*δ) ≤ 1/10^14 := by
  obtain ⟨hp,hu⟩ := ht
  simp only [sliceError,aspect,dThree]
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu hp.le]

theorem steps_small (ht : tiny δ) :
    0 < dOne δ ∧ dOne δ ≤ dTwo δ ∧ 0 < dTwo δ ∧ dTwo δ ≤ dThree δ ∧
    0 < dThree δ ∧ dThree δ ≤ δ := by
  unfold dOne dTwo dThree
  obtain ⟨hp,_⟩ := ht
  exact ⟨by positivity,by linarith,by positivity,by linarith,by positivity,by linarith⟩

theorem second_ok (hs : Narrow s) (ht : tiny δ) (he : δ ≤ s^2) (hn : nearSlopes s h b) :
    feasible s .back b ⟨mixAt s .go 3 3,0⟩ (lineOne s b δ) (lineTwo s h b δ)
      (dOne δ*5/22) (0.115*dTwo δ) (dOne δ) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,_⟩ := hn
  obtain ⟨ha,_,hb,hc,_,hd⟩ := steps_small ht
  have hz := ht.2
  have hm : slope₂ s b+0.4*dTwo δ ≤ -2.2 := by linarith
  refine ray_ok (m := slope₂ s b) (a := 2.25) (c := 2.1) hs rfl
    (by positivity) ha (by unfold dOne;linarith) (by linarith)
    ((error_two ht).trans (by norm_num)) (by positivity) ?_ ?_ ?_ ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hm ha.le]
  · rw [abs_le];constructor <;> linarith
  · simp only [lineTwo,beamAt,abs_le]
    constructor <;> linarith
  · rw [edgeB];linarith
  · simp only [lineTwo,beamAt,twoHeight,dOne]
    linarith

theorem third_ok (hs : Narrow s) (ht : tiny δ) (he : δ ≤ s^2) (hn : nearSlopes s h b) :
    feasible s .go h ⟨twoHeight s b,-slope₂ s b⟩ (lineTwo s h b δ) (lineThree s h b δ)
      (dTwo δ*10/39) (0.68*dThree δ) (dTwo δ) := by
  obtain ⟨⟨_,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := hn
  obtain ⟨_,_,hb,_,hc,hd⟩ := steps_small ht
  have hz := ht.2
  have hm : slope₃ s h b+0.2*dThree δ+1.95 ≤ -slope₂ s b := by linarith
  refine ray_ok (m := slope₃ s h b) (a := 0.26) (c := 0.53) hs rfl
    (by positivity) hb (by unfold dTwo;linarith) (by linarith)
    ((error_three ht).trans (by norm_num)) (by positivity) ?_ ?_ ?_ ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hm hb.le]
  · rw [abs_le];constructor <;> linarith
  · simp only [lineThree,beamAt,abs_le]
    constructor <;> linarith
  · have hh : 2 ≤ edgeB s .go := by simp [edgeB,sq_nonneg]
    linarith only [mul_le_mul_of_nonneg_left hh hc.le,hc]
  · simp only [lineThree,beamAt,threeHeight,dTwo]
    linarith

theorem fourth_ok (hs : Narrow s) (ht : tiny δ) (he : δ ≤ s^2) (hn : nearSlopes s h b)
    (hδ : fourHeight s h b 0+δ ≤ 1/4) :
    feasible s .back 0 ⟨threeHeight s h b,-slope₃ s h b⟩ (lineThree s h b δ) (level (1/4))
      (dThree δ*25/24) (0.35*δ) (dThree δ) := by
  obtain ⟨_,⟨_,h₄⟩,h₅,h₆⟩ := hn
  obtain ⟨hp,hz⟩ := ht
  have hm : slope₄ s h b+0.42*δ+0.48 ≤ -slope₃ s h b := by linarith
  have hv : 0 < dThree δ := by unfold dThree; positivity
  refine ray_ok (m := slope₄ s h b) (a := 0.76) (c := 0.76) hs rfl
    (by positivity) hv (by unfold dThree;linarith) (by linarith)
    ((error_four ⟨hp,hz⟩).trans (by norm_num)) (by positivity) ?_ ?_ ?_ ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hm hv.le]
  · rw [abs_le];constructor <;> linarith
  · simp only [level,abs_le]
    constructor <;> linarith
  · rw [edgeB];linarith
  · unfold fourHeight at hδ
    simp only [level,dThree]
    linarith

end
end Rise
