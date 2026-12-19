import Power

/-!
Transfer a quadratic lower bound using one small interval and one
tap that has already been supplied. No limiting argument occurs here.
-/
namespace Rise
noncomputable section
open Real
variable {s p r σ m δ k ρ η A : ℝ} {P O : Ledger s} {d : Way} {t : Beam}

def testLine (p m δ k : ℝ) : Beam := ⟨p+k/2,m+δ/8⟩

theorem within_test {D : Patch s} (hx : D.x = D.k) (hm : m+3/10 ≤ σ) (he : δ ≤ 1/256) :
    WithinPatch D [⟨p,σ⟩] (testLine p m δ D.k) (D.k/2) := by
  have hr : m+δ/8+1/4 ≤ σ := by linarith
  constructor
  · intro x h
    refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
    simp only [Beam.eval,testLine]
    linarith only [mul_le_mul_of_nonneg_right hr h.1,h.1]
  · intro x h h'
    have hh : 2*D.k ≤ x := by
      by_contra! hn
      exact h' ⟨by linarith [h.1],by linarith⟩
    refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
    simp only [Beam.eval,testLine]
    linarith only [mul_le_mul_of_nonneg_right hr h.1,hh]

theorem right_test (hs : Narrow s) {D : Patch s} (hr : D.r = δ/64)
    (hm : |m| ≤ 5/2) (he : p+m*edgeB s d = r) {y : ℝ} (hy : band (D.y d) D.r y) :
    r ≤ testLine p m δ D.k y := by
  have hl := (edge_bounds hs d).1
  have hb : D.r ≤ 1/256 := D.limit.trans (small_square hs).2
  have hp := D.pr
  have h₁ : 1 ≤ y ∧ |y-edgeB s d| ≤ 2*D.r := by
    rw [abs_le]
    cases d <;> simp only [band,Patch.y,edgeY] at hy <;>
      simp only [edgeB] at * <;> exact ⟨by linarith, by linarith, by linarith⟩
  have h₂ : |m*(y-edgeB s d)| ≤ 5/2*(2*D.r) := by
    rw [abs_mul]
    exact mul_le_mul hm h₁.2 (abs_nonneg _) (by norm_num)
  simp only [testLine,Beam.eval]
  linarith only [he,hr,(abs_le.mp h₂).1,mul_le_mul_of_nonneg_left h₁.1
    (show 0 ≤ δ by linarith),D.pos,hp]

theorem output_test (hs : Narrow s) {D : Patch s} (hr : D.r = δ/64)
    (hm : |m| ≤ 5/2) (ht : |t.slope| ≤ 3) (he : p+m*edgeC s+δ ≤ t 0)
    {z : ℝ} (hz : band D.z (D.w d) z) :
    testLine p m δ D.k z ≤ t (edgeC s-z) := by
  have hp := D.pr
  have h₁ := edge_strip D d hz hs
  have hh : 0 ≤ δ := by linarith
  have hv : z ≤ 2 := by linarith [(edge_bounds hs d).2.2.2.1]
  have h₂ : m*(edgeC s-z) ≥ -(5/2)*(2*D.r) := by
    have hu := mul_le_mul_of_nonneg_right (abs_le.mp hm).1 h₁.1
    linarith only [hu,h₁.2]
  have h₃ := narrow_probe ht D d hz hs
  change p+D.k/2+(m+δ/8)*z ≤ t (edgeC s-z)
  linarith only [hr,he,h₂,h₃,mul_le_mul_of_nonneg_left hv hh,D.size,hp]

def nextFactor (A : ℝ) := (A/2)*(A/65536)^2

theorem next_pos (ha : 0 < A) : 0 < nextFactor A := by unfold nextFactor; positivity

theorem next_small (ha : 0 < A) (hu : A ≤ 1/2) : nextFactor A ≤ A/512 := by
  have he : (A/65536)^2 ≤ 1/256 := by nlinarith
  unfold nextFactor
  linarith only [mul_le_mul_of_nonneg_left he ha.le]

theorem step_power_at (E : Link P O d r) (hs : Narrow s)
    (hf : P.fed ⟨p,σ⟩) (hA : PriceAt P p A) (ha : 0 < A) (hu : A ≤ 1/2)
    (hm : m = (r-p)/edgeB s d) (habs : |m| ≤ 5/2) (hσ : m+3/10 ≤ σ)
    (hd : 0 < δ) (he : δ ≤ s^2) (hδ : δ ≤ A/512)
    (ht : |t.slope| ≤ 3) (hb : mixAt s d p r+δ ≤ t 0) :
    nextFactor A*δ^2*s*log 2 ≤ O.charge [t] := by
  let η := A/512
  let ρ := δ/64
  let k := η*ρ
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/1024 := by unfold η; linarith
  have hr : 0 < ρ := by unfold ρ; positivity
  have hk : 0 < k := mul_pos hη hr
  have hk' : k ≤ ρ := mul_le_of_le_one_left hr.le (by linarith)
  have hr' : ρ ≤ s^2 := by unfold ρ;linarith
  let D := edgePatch hs hk hk' hr'
  have hD : Fine D η := by
    refine ⟨hη,hη',?_,le_rfl⟩
    change δ/64 ≤ A/512/16
    linarith
  have h₁ : p + m*edgeB s d = r := by
    rw [hm]
    exact segment_right hs d p r
  have h₂ : p + m*edgeC s + δ ≤ t 0 := by
    rw [← segment_out] at hb
    rw [hm]
    exact hb
  have h₃ : δ ≤ 1/256 := he.trans (small_square hs).2
  have hy : ∀ y, band (D.y d) D.r y → r ≤ testLine p m δ k y :=
    fun y hy => right_test hs (D := D) rfl habs h₁ hy
  have hz : ∀ z, band D.z (D.w d) z → testLine p m δ k z ≤ t (edgeC s-z) :=
    fun z hz => output_test hs (D := D) rfl habs ht h₂ hz
  have hc := local_increment E hs hD (half_pos hk) t (within_test rfl hσ h₃) hy hz
  have hf' : P.charge [⟨p,σ⟩] = 0 := by apply P.free; simpa using hf
  rw [hf', zero_add] at hc
  have ht' : |(testLine p m δ k).slope| ≤ 3 := by
    change |m+δ/8| ≤ 3
    rw [abs_le] at habs ⊢
    constructor <;> linarith [habs.1,habs.2]
  have hlow := hA (testLine p m δ k) (k/2) (half_pos hk) (by linarith)
    (by unfold ρ at hk'; linarith) ht' (by rw [eval_zero];exact le_rfl)
  have hmono : P.charge [testLine p m δ k] ≤ P.charge [testLine p m δ k,⟨p,σ⟩] := by
    apply P.mono
    simp
  have hcost : A*(k/2)^2*s*log 2 ≤ O.charge [t]+96*η*(k/2)*(s*k)*log 2 :=
    hlow.trans (hmono.trans hc)
  have hp := hs.1
  have hl : 0 < log 2 := by linarith [log2_range.1]
  have h₄ : 0 ≤ A*(k/2)^2*s*log 2 := by positivity
  have heq : nextFactor A*δ^2*s*log 2 = A/2*(k/2)^2*s*log 2 := by
    unfold nextFactor k η ρ
    ring
  rw [heq]
  unfold η at hcost
  linarith only [hcost,h₄]

theorem step_power (E : Link P O d r) (hs : Narrow s)
    (hf : P.fed ⟨p,σ⟩) (hA : PriceAt P p A) (ha : 0 < A) (hu : A ≤ 1/2)
    (habs : |(r-p)/edgeB s d| ≤ 5/2) (hσ : (r-p)/edgeB s d+3/10 ≤ σ) :
    PriceAt O (mixAt s d p r) (nextFactor A) :=
  fun _ _ hd he hδ ht hb => step_power_at E hs hf hA ha hu rfl habs hσ hd he
    (hδ.trans (next_small ha hu)) ht hb

end
end Rise
