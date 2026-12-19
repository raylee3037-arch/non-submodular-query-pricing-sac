import Guarded

namespace Rise
noncomputable section
open Real Slot
variable {s h a b t : ℝ} {G : SectorGate}
variable {A : Family} [∀ n i, AddCommGroup (A n i)] {T : Terms A s (1/4)}
variable {C : ChainRules (s^3)}

def lowShare (G : SectorGate) := G.m-2*G.e
def highShare (G : SectorGate) := G.m+2*G.e
def lowMix (G : SectorGate) (a b : ℝ) :=
  min (b+lowShare G*(a-b)) (b+highShare G*(a-b))
def highMix (G : SectorGate) (a b : ℝ) :=
  max (b+lowShare G*(a-b)) (b+highShare G*(a-b))

theorem pass_low (hh : t ≤ lowMix G a b) : Pass G a b t := by
  rcases le_total b a with hl|hl
  · exact pass_left hl (hh.trans (min_le_left _ _))
  · exact pass_right hl (hh.trans (min_le_right _ _))

theorem cover_high (hh : highMix G a b ≤ t) : CommonPoint G a b t := by
  rcases le_total b a with hl|hl
  · exact common_point hl ((le_max_right _ _).trans hh)
  have hv := (le_max_left _ _).trans hh
  have hn := sub_nonpos.mpr hl
  unfold lowShare at hv
  refine ⟨a-b, b-(a-b)*G.e, ?_, ?_, ?_⟩
  · intro x hx
    linarith only [mul_le_mul_of_nonpos_right hx.2 hn]
  · intro x hx
    linarith only [mul_le_mul_of_nonpos_right hx.2 hn]
  · intro x hx
    linarith only [hv,mul_le_mul_of_nonpos_right hx.1 hn]

theorem low_when_left (hG : 0 ≤ G.e) (hab : b ≤ a) :
    lowMix G a b = b+lowShare G*(a-b) := by
  apply min_eq_left
  unfold lowShare highShare
  linarith only [mul_nonneg hG (sub_nonneg.mpr hab)]

theorem high_when_left (hG : 0 ≤ G.e) (hab : b ≤ a) :
    highMix G a b = b+highShare G*(a-b) := by
  apply max_eq_right
  unfold lowShare highShare
  linarith only [mul_nonneg hG (sub_nonneg.mpr hab)]

def need (G : SectorGate) (b t : ℝ) :=
  max (b+(t-b)/lowShare G) (b+(t-b)/highShare G)

theorem need_ok (hl : 0 < lowShare G) (hu : 0 < highShare G) (b t : ℝ) :
    t ≤ lowMix G (need G b t) b := by
  obtain ⟨h₁,h₂⟩ := (max_le_iff.mp (le_refl (need G b t)))
  apply le_min
  · linarith only [(div_le_iff₀ hl).mp (le_sub_iff_add_le'.mpr h₁)]
  · linarith only [(div_le_iff₀ hu).mp (le_sub_iff_add_le'.mpr h₂)]

/-- The real branch, the guarded branch and three reverse demands.
All entries are scalar heights. -/
structure Estimate where
  p : ℝ
  z : ℝ
  M₁ : ℝ
  M₂ : ℝ
  M₃ : ℝ
  q : ℝ
  top₂ : ℝ
  top₃ : ℝ
  top₄ : ℝ

def ret (s : ℝ) := bwd s (1/4)

def Admissible (s h : ℝ) (L : Estimate) :=
  0 ≤ L.p ∧ 0 ≤ L.z ∧ L.z ≤ 3 ∧ L.p ≤ L.M₃ ∧
  L.p ≤ lowMix (fwd s) (lowMix (ret s) 3 0) h ∧
  L.q ≤ lowMix (ret s) 3 L.z ∧
  3 < L.M₁ ∧ L.q ≤ L.M₂ ∧ 0 ≤ L.M₃ ∧
  L.M₂ ≤ lowMix (ret s) L.M₁ L.z ∧ L.M₃ ≤ lowMix (fwd s) L.M₂ h ∧
  1/4 ≤ lowMix (ret s) L.M₃ 0 ∧ 1/4 ≤ lowMix (ret s) L.p L.z ∧
  highMix (ret s) 3 L.z ≤ L.top₂ ∧ highMix (fwd s) L.q h ≤ L.top₃ ∧
  highMix (ret s) L.p 0 ≤ L.top₄ ∧
  L.top₂ < L.M₂ ∧ L.top₃ < L.M₃ ∧ L.top₄ < 1/4

def Estimate.lower (L : Estimate) (f r V : ℝ) :=
  (L.M₁-3)*f + (L.M₂-L.top₂)*r + (L.M₃-L.top₃)*f + (1/4-L.top₄)*r -
  ((L.M₁-3)+(L.M₂-L.q)+(L.M₃-L.p))*V

def Estimate.upper (s : ℝ) (L : Estimate) := 1/4-lowMix (ret s) L.p 0

theorem estimate_bounds {L : Estimate} (E : Trial T C h L.p L.M₃ L.z)
    (hs : Narrow s) (hc : Admissible s h L) :
    s^3*L.lower (outward s) (returning s (1/4)) (log 2) ≤ debt T h ∧
    debt T h ≤ L.upper s*unitK s := by
  obtain ⟨hp,hz,hz',hm,hsup,hq,h₁,h₂,_,h₁₂,h₂₃,h₃₄,ha,hu₂,hu₃,hu₄,hk₂,hk₃,hk₄⟩ := hc
  obtain ⟨hs₀,_,hv,hf,hr⟩ := layout_narrow hs
  change Legal (ret s) at hr
  let I := single (fwd s) 3 3
  let J₁ := twoPath s (1/4) 3 3 L.z
  have hs₁ : Fits (s^3) I (ret s).x := ⟨rfl,hf,rfl,rfl⟩
  have hs₂ : Fits (s^3) J₁ (fwd s).x := ⟨hs₁,hr,rfl,rfl⟩
  have hi : Fed I 3 := ⟨3,le_rfl,pass_left le_rfl (by simp)⟩
  have hj : Fed J₁ L.q := ⟨3,hi,pass_low hq⟩
  have h₀ : Pass (fwd s) 3 3 3 := pass_left le_rfl (by simp)
  have ht : T.tap (beforeLast T h (T.leaf W 0 0)) L.p :=
    T.down (turn_supply T (T.at_leaf X 0 _) (T.at_leaf Y 0 _) (T.at_leaf W 0 _) h₀
      (pass_low (G := ret s) le_rfl)) (T.at_leaf Y 1 _) (pass_low hsup)
  have he := single_exchange E hs ht hm hz (pass_low h₃₄) (pass_low ha)
  have hb₁ := fresh_lower C hf rfl (common_point (a := 3) (b := 3) le_rfl (by simp)) h₁
  have hb₂ := swap_step (compare_step C hs₁ hr rfl hi h₁.le (pass_low h₁₂) (cover_high hu₂) hk₂)
  have hb₃ := swap_step (compare_step C hs₂ hf rfl hj h₂ (pass_low h₂₃) (cover_high hu₃) hk₃)
  have hb₄ := fresh_lower C hr rfl (cover_high hu₄) hk₄
  have hr' : coeff (ret s) = returning s (1/4) := bwd_coeff hs₀ hv
  rw [fwd_coeff hs₀] at hb₁ hb₃
  rw [hr'] at hb₂ hb₄
  constructor
  · simp only [partPath,I,J₁,twoPath,ret,Estimate.lower] at he hb₁ hb₂ hb₃ hb₄ ⊢
    linarith only [he,hb₁,hb₂,hb₃,hb₄]
  · have hk : lowMix (ret s) L.p 0 ≤ 1/4 :=
      ((min_le_left _ _).trans ((le_max_left _ _).trans hu₄)).trans hk₄.le
    exact E.cap _ _ (T.up ht (T.at_leaf W 0 0) (pass_low (G := ret s) le_rfl)) hk

theorem relative_estimate {L : Estimate} (E : Trial T C h L.p L.M₃ L.z)
    (hs : Narrow s) (hc : Admissible s h L) (h₀ : 0 ≤ debt T h) :
    L.lower (outward s) (returning s (1/4)) (log 2) / log 2 ≤ debt T h/unitK s ∧
    debt T h/unitK s ≤ L.upper s := by
  have hu := unit_bounds hs.1
  obtain ⟨hl,hk⟩ := estimate_bounds E hs hc
  have hb := (div_le_iff₀ hu.1).mpr hk
  refine ⟨?_,hb⟩
  have hn := div_nonneg h₀ hu.1.le
  have ht := mul_le_mul_of_nonneg_left hu.2.1 hn
  rw [div_mul_cancel₀ _ hu.1.ne'] at ht
  rw [div_le_iff₀ (by linarith [log2_range.1] : 0 < log 2)]
  apply le_of_mul_le_mul_left _ (pow_pos hs.1 3)
  exact hl.trans (ht.trans_eq (by ring))

end
end Rise
