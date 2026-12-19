import CostCeiling

/-!
A finite bound without a mesh. At the first equal-height gate we use
an additional tap on the fresh left leaf. Later gates have slope slack.
-/
namespace Rise
noncomputable section
open Real
variable {s p r σ δ k ρ η A : ℝ} {P O : Ledger s} {d : Way} {t : Beam}

/-- On a fresh leaf, successive readings cost the integral of the
increase of the upper mask. Keep only the rectangle [0,2k] of height a. -/
def FreshMasks (P : Ledger s) (p : ℝ) :=
  ∀ (f g : Beam) (k a : ℝ), 0 < k → k ≤ s^2 → 0 ≤ a →
    (∀ x, 0 ≤ x → x ≤ 2*k → max p (f x) + a ≤ g x) →
      a*localMass s .go k k*log 2 ≤ P.charge [g,f] - P.charge [f]

def PriceAt (P : Ledger s) (p A : ℝ) :=
  ∀ (t : Beam) (δ : ℝ), 0 < δ → δ ≤ s^2 → δ ≤ A → |t.slope| ≤ 3 →
    p+δ ≤ t 0 → A*δ^2*s*log 2 ≤ P.charge [t]

def edgePatch (_hs : Narrow s) (hk : 0 < k) (ha : k ≤ ρ) (hb : ρ ≤ s^2) : Patch s where
  x := k
  k := k
  r := ρ
  pos := hk
  left := le_rfl
  right := by unfold spanS; linarith
  size := ha
  limit := hb

theorem edge_strip (D : Patch s) (d : Way) {z : ℝ} (hz : band D.z (D.w d) z)
    (hs : Narrow s) : 0 ≤ edgeC s-z ∧ edgeC s-z ≤ 2*D.r := by
  have hw := (patch_width d D hs).2.1
  unfold Patch.z at hz
  constructor <;> linarith [hz.1,hz.2]

theorem narrow_probe (ht : |t.slope| ≤ 3) (D : Patch s) (d : Way) {z : ℝ}
    (hz : band D.z (D.w d) z) (hs : Narrow s) :
    t 0-6*D.r ≤ t (edgeC s-z) := by
  obtain ⟨hz₁,hz₂⟩ := edge_strip D d hz hs
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp ht).1 hz₁
  simp only [Beam.eval]
  linarith only [hh,hz₂]

def tiltBase (δ k : ℝ) : Beam := ⟨3,δ/(2*k)⟩

theorem first_within {D : Patch s} (hx : D.x = D.k) (hd : 0 < δ) :
    WithinPatch D [tiltBase δ D.k] (level (3+δ)) δ := by
  have hk := D.pos
  have hp : 0 < δ/(2*D.k) := by positivity
  constructor
  · intro x h
    refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
    rw [level_eval]
    change 3+δ-δ ≤ 3+δ/(2*D.k)*x
    linarith only [mul_nonneg hp.le h.1]
  · intro x h he
    have hu : 2*D.k ≤ x := by
      by_contra! hh
      exact he ⟨by linarith [h.1], by linarith⟩
    refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
    rw [level_eval]
    change 3+δ ≤ 3+δ/(2*D.k)*x
    have hm := mul_le_mul_of_nonneg_left hu hp.le
    rw [div_mul_cancel₀ _ (by positivity : 2*D.k ≠ 0)] at hm
    exact add_le_add_right hm 3

theorem first_gain (hs : Narrow s) (hf : FreshMasks P 3) (hk : 0 < k) (he : k ≤ s^2)
    (hd : 0 < δ) :
    δ/2 * (s*(k/2)/2) * log 2 ≤
      P.charge [level (3+δ), tiltBase δ k] - P.charge [tiltBase δ k] := by
  have hmk := (localMass_bounds hs .go (half_pos hk) (half_pos hk).le
    (by linarith [(small_square hs).2]) (by linarith [(small_square hs).2]) (x := k/2)).1
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmk (half_pos hd).le)
    (by linarith [log2_range.1])).trans (hf _ _ _ _ (half_pos hk) (by linarith) (half_pos hd).le ?_)
  intro x _ hu
  have hp : 0 < δ/(2*k) := by positivity
  have ht := mul_le_mul_of_nonneg_left (show x ≤ k by linarith) hp.le
  have hb : δ/(2*k)*(2*k) = δ := div_mul_cancel₀ _ (by positivity)
  rw [level_eval,← le_sub_iff_add_le]
  exact max_le (by linarith) (show 3+δ/(2*k)*x ≤ 3+δ-δ/2 by linarith only [ht,hb])

def firstFactor : ℝ := 1/4194304
theorem equal_gate_power (E : Link P O .go 3) (hs : Narrow s) (hf : FreshMasks P 3) :
    PriceAt O (mixAt s .go 3 3) firstFactor := by
  intro t δ hd he _ ht hb
  rw [show mixAt s .go 3 3 = 3 by unfold mixAt;ring] at hb
  let ρ := δ/64
  let k := ρ/1024
  have hp : 0 < ρ := by unfold ρ; positivity
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ ρ := by unfold k; linarith
  have hr : ρ ≤ s^2 := by unfold ρ; linarith
  let D := edgePatch hs hk hk' hr
  have hD : Fine D (1/1024) := by
    change Fine (edgePatch hs hk hk' hr) _
    refine ⟨by norm_num,le_rfl,?_,?_⟩
    · change δ/64 ≤ _
      linarith [(small_square hs).2]
    · change ρ/1024 ≤ 1/1024*ρ
      linarith
  have ho : ∀ z, band D.z (D.w .go) z → level (3+δ/2) z ≤ t (edgeC s-z) := by
    intro z hz
    rw [level_eval]
    have h₁ := narrow_probe ht D .go hz hs
    change t 0-6*(δ/64) ≤ _ at h₁
    linarith
  have ha := local_increment E hs hD (half_pos hd) t
    (first_within rfl (half_pos hd)) (fun y _ => by rw [level_eval];linarith) ho
  have hu := first_gain hs hf hk (hk'.trans hr) (half_pos hd)
  change P.charge [level (3+δ/2),tiltBase (δ/2) k] ≤
    P.charge [tiltBase (δ/2) k] + (O.charge [t]+96*(1/1024)*(δ/2)*(s*k)*log 2) at ha
  unfold k ρ firstFactor at *
  linarith only [ha,hu]

end
end Rise
