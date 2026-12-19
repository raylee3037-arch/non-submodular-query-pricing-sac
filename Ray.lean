import Slice

namespace Rise
noncomputable section
open Real
variable {s r k ρ Δ : ℝ} {P O : Ledger s} {f g t : Beam} {d : Way}

def sliceError (d : Way) (k ρ : ℝ) := aspect d*k/ρ + 140*ρ
def sliceToll (s : ℝ) (d : Way) (k ρ Δ : ℝ) := sliceError d k ρ*Δ*(s*k)*log 2

/-- Scalar conditions sufficient for a comparison on one interval. -/
def feasible (s : ℝ) (d : Way) (r : ℝ) (f g t : Beam) (k ρ Δ : ℝ) :=
  0 < k ∧ k ≤ ρ ∧ ρ ≤ s^2 ∧ 0 < Δ ∧ sliceError d k ρ ≤ 1 ∧
  g.base ≤ f.base+Δ ∧ g.slope ≤ f.slope ∧ g.base-f.base ≤ 2*k*(f.slope-g.slope) ∧
  r+2*ρ*|g.slope| ≤ g (edgeB s d) ∧
  g (edgeC s) + 2*ρ*|g.slope+t.slope| ≤ t.base

theorem feasible_step (E : Link P O d r) (hs : Narrow s) (hs' : s ≤ 1/128)
    (hf : P.fed f) (H : feasible s d r f g t k ρ Δ) :
    P.charge [g] ≤ O.charge [t] + sliceToll s d k ρ Δ := by
  obtain ⟨hk,ha,hb,hd,hl,h₀,h₁,h₂,hy,hz⟩ := H
  let D := edgePatch hs hk ha hb
  apply edge_step E hs hs' (D := D) hl hd hf t
  · constructor
    · intro x hx
      refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
      unfold Beam.eval
      linarith only [h₀,mul_le_mul_of_nonneg_right h₁ hx.1]
    · intro x hx hh
      have he : 2*k ≤ x := by
        by_contra! hn
        exact hh (show band k k x from ⟨by linarith [hx.1],by linarith⟩)
      refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
      unfold Beam.eval
      linarith only [h₂,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h₁)]
  · intro y h
    have h' : |edgeB s d-y| ≤ 2*ρ := by
      change band (edgeY s d ρ) ρ y at h
      rw [abs_le]
      cases d <;> simp only [band,edgeY] at h <;> constructor <;> linarith
    have h₃ := le_abs_self (g (edgeB s d)-g y)
    rw [eval_dist] at h₃
    linarith only [hy,h₃,mul_le_mul_of_nonneg_left h' (abs_nonneg g.slope)]
  · intro z h
    obtain ⟨hh,hu⟩ := edge_strip D d h hs
    change edgeC s-z ≤ 2*ρ at hu
    have hx := mul_le_mul_of_nonneg_right (neg_abs_le (g.slope+t.slope)) hh
    unfold Beam.eval at hz ⊢
    linarith only [hz,hx,mul_le_mul_of_nonneg_left hu (abs_nonneg (g.slope+t.slope))]

/-- The equal-height first gate, with two fresh variables at 3.
Add them to the original variables and zero the original pair, then
restrict the output. These are the two-leaf versions of Paired. -/
structure SmallCopy (E : Link P O .go 3) (D : Patch s) (t : Beam) where
  shifted : ℝ
  onWhole : ℝ
  reindex : O.charge [t] = shifted
  zero : onWhole ≤ shifted
  restrict : (E.reference D).cost (level 3) (level 3) (t.flip (edgeC s)) ≤ onWhole

theorem equal_harmonic {a b m v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : v ≤ a) (hr : v ≤ b) (hm : 0 < m) (hn : m < 1) :
    v ≤ (m/a+(1-m)/b)⁻¹ := by
  have hu : 0 < 1-m := by linarith
  rw [← one_div,le_div_iff₀ (by positivity : 0 < m/a+(1-m)/b)]
  have h₁ : v*(m/a) ≤ m := by rw [← mul_div_assoc,div_le_iff₀ ha];nlinarith
  have h₂ : v*((1-m)/b) ≤ 1-m := by rw [← mul_div_assoc,div_le_iff₀ hb];nlinarith
  linarith

theorem fresh_slice (E : Link P O .go 3) (R : ∀ D t, SmallCopy E D t)
    (hs : Narrow s) (hs' : s ≤ 1/128) (hk : 0 < k) (he : k ≤ s^2) (hd : 0 < Δ)
    (ht : 3+Δ+2*k*|t.slope| ≤ t.base) :
    49/50*Δ*(s*k)*log 2 ≤ O.charge [t] := by
  let D := edgePatch hs hk le_rfl he
  let M := E.reference D
  have H := R D t
  rw [H.reindex]
  apply le_trans _ (H.restrict.trans H.zero)
  rw [(E.reference D).translate]
  have hz : ∀ z, band D.z (D.w .go) z →
      level Δ z ≤ ((t.flip (edgeC s)).minus (level 3)) z := by
    intro z h
    rw [level_eval,minus_eval,flip_eval,level_eval]
    obtain ⟨h₁,h₂⟩ := edge_strip D .go h hs
    change edgeC s-z ≤ 2*k at h₂
    unfold Beam.eval
    linarith only [ht,mul_le_mul_of_nonneg_right (neg_abs_le t.slope) h₁,
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg t.slope)]
  apply le_trans _ (M.mask _ _ _ _ hz)
  obtain ⟨hw,_,h₁,h₂⟩ := patch_width .go D hs
  obtain ⟨hl,hu,_⟩ := patch_weight .go D hs
  refine le_trans ?_ (M.field Δ (64*D.r) hd hw h₁ h₂ (by linarith) (by linarith)
    (fun _ _ => patch_cover .go D hs) (fun _ _ => small_oscillation hs))
  obtain ⟨hx,hu',hy,hv,_,_,_,hr⟩ := patch_coords .go D hs
  have h₃ : 99/100*(s*k) ≤ D.a .go := mass_99 hs hs' .go hk hx.le
    (by linarith) (by linarith [(small_square hs).2])
  have h₄ : 99/100*(s*k) ≤ D.b .go := mass_99 hs hs' .go hk
    (show 0 ≤ D.y .go by linarith) hv (by linarith [(small_square hs).2])
  have hp := hs.1
  have hm : 0 < 99/100*(s*k) := by positivity
  have h₅ := equal_harmonic (hm.trans_le h₃) (hm.trans_le h₄) h₃ h₄
    (show 0 < D.m .go by linarith) (by linarith)
  have h₆ : 99/100*log 2 ≤ max (log 2-64*D.r) 0 := by
    apply le_trans _ (le_max_left _ _)
    change 99/100*log 2 ≤ log 2-64*k
    nlinarith [log2_range.1]
  have hn : 0 < log 2 := by linarith [log2_range.1]
  have hz' := mul_le_mul (mul_le_mul_of_nonneg_left h₅ hd.le) h₆
    (by positivity) (mul_pos hd (hm.trans_le h₅)).le
  linarith only [hz',mul_pos (mul_pos hd (mul_pos hp hk)) hn]

end
end Rise
