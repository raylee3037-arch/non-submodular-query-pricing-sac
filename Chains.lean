import Sectors
import FromGates

/-!
The restricted uses of SAC 6.10, 6.19, 6.23–24 and 14.3 for independent
binary chains. A node always adds a fresh right factor. The two real-valued
difference prices are conditional on different output readings.
-/
namespace Rise
noncomputable section
open Real

inductive Path where
  | root (center floor : ℝ)
  | node (prev : Path) (gate : SectorGate) (right : ℝ)

def Fits (w : ℝ) : Path → ℝ → Prop
  | .root x _, y => x = y
  | .node p G _, y => Fits w p G.x ∧ Legal G ∧ G.w = w ∧ G.z = y

def Fed : Path → ℝ → Prop
  | .root _ h, a => a ≤ h
  | .node p G b, a => ∃ v, Fed p v ∧ Pass G v b a

def single (G : SectorGate) (a b : ℝ) := Path.node (.root G.x a) G b
def spread (G : SectorGate) :=
  amplitude (min G.x G.y) G.z (max G.x G.y) G.w

def coeff (G : SectorGate) :=
  refUnit (spread G) G.m (|G.x|+G.w) (|G.y|+G.w)

theorem fwd_coeff {s : ℝ} (h : 0 < s) : coeff (fwd s) = outward s := by
  simp [coeff, spread, fwd, outward, min_eq_left (show -s ≤ s by linarith),
    max_eq_right (show -s ≤ s by linarith), abs_of_pos h]

theorem bwd_coeff {s β : ℝ} (h : 0 < s) (hβ : β < 1) :
    coeff (bwd s β) = returning s β := by
  have hp := div_pos h (sub_pos.mpr hβ)
  simp [coeff, spread, bwd, returning, min_eq_right (neg_nonpos.mpr hp.le),
    max_eq_left (neg_nonpos.mpr hp.le), abs_of_pos hp]

/-- After attaching the difference D at M, the right input at r is fixed.
The gate in the remaining argument is an additive map. The last two fields
are order-independence, once for each output, with the same first charge. -/
structure AfterDifference (G : SectorGate) (M r t actual ref d₁ d₂ : ℝ) where
  I : Type
  O : Type
  [inputGroup : AddCommGroup I]
  [outputGroup : AddCommGroup O]
  x : I
  x' : I
  act : I →+ O
  tapped : I → Prop
  supplied : O → Prop
  attached : tapped (x - x')
  propagate : ∀ i, tapped i → Pass G M r t → supplied (act i)
  price : O → ℝ
  addFree : ∀ u v, supplied u → price (u + v) = price v
  firstD : ℝ
  order₁ : actual + d₁ = firstD + price (act x)
  order₂ : ref + d₂ = firstD + price (act x')

attribute [instance] AfterDifference.inputGroup AfterDifference.outputGroup

theorem exchange_outputs {G : SectorGate} {M r t u v d₁ d₂ : ℝ}
    (E : AfterDifference G M r t u v d₁ d₂) (hp : Pass G M r t) :
    u + d₁ = v + d₂ := by
  have h := E.addFree _ (E.act E.x') (E.propagate _ E.attached hp)
  rw [map_sub, sub_add_cancel] at h
  rw [E.order₁, E.order₂, h]

/-- Boundaries of the cited results, quantified before choosing the experiment.
mixed denotes the price on the sums of original and independent pointed inputs.
pointed denotes the price after zeroing both original inputs. -/
structure ChainRules (w : ℝ) where
  cost : Path → ℝ → ℝ
  mixed : SectorGate → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  pointed : SectorGate → ℝ → ℝ → ℝ → ℝ
  -- SAC 14.3 and the exact fixed-direction ratios in the following remark.
  field : ∀ G h, Legal G → G.w = w → 0 < h →
    (∀ x y, band G.x G.w x → band G.y G.w y → band G.z G.w (G.m*x+(1-G.m)*y)) →
    h * harmonicRate G.x G.y G.m w (spread G) ≤ cost (single G 0 0) h
  -- 6.23(i), reversible at both original heights.
  shift : ∀ G a b t l k, Legal G → G.w = w →
    (∀ x, band 1 G.e x → a ≤ k+l*x) → (∀ y, band 0 G.e y → b ≤ k+l*y) →
    cost (single G a b) t = mixed G a b t l k
  -- 6.24 on the list of two sums, setting the two old variables to zero.
  zeroOld : ∀ G a b t l k, Legal G → G.w = w →
    pointed G t l k ≤ mixed G a b t l k
  -- 6.23(ii) followed by the mask order of §5.4.
  move : ∀ G t l k h, Legal G → G.w = w →
    (∀ z, band G.m G.e z → h ≤ t-(k+l*z)) →
    cost (single G 0 0) h ≤ pointed G t l k
  -- The shared argument is the fresh right input at r. D is the difference
  -- between the old chain output and its fresh substitute at b, tapped at M.
  D : Bool → Path → SectorGate → ℝ → ℝ → ℝ → ℝ → ℝ
  -- §4 defect bound applied after the real output.
  cap : ∀ p G r b M t, Fits w p G.x → Legal G → G.w = w → Fed p b → b ≤ M →
    D false p G r b M t ≤ (M-b) * (mass G.x w * log 2)
  -- 6.24 after the reference output, retaining the old chain only.
  retain : ∀ p G r b M t, Fits w p G.x → Legal G → G.w = w →
    cost p M ≤ D true p G r b M t
  -- 6.19: for either output we may attach D first. Exchange is proved above.
  attachD : ∀ p G r b M t, Fits w p G.x → Legal G → G.w = w →
    AfterDifference G M r t (cost (.node p G r) t) (cost (single G b r) t)
      (D false p G r b M t) (D true p G r b M t)

variable {w : ℝ}

theorem fresh_lower (C : ChainRules w) {G : SectorGate} (hg : Legal G) (hw : G.w = w)
    {a b t p : ℝ} (hp : CommonPoint G a b p) (ht : p < t) :
    w * (t-p) * coeff G ≤ C.cost (single G a b) t := by
  obtain ⟨l,k,hx,hy,hz⟩ := hp
  have hm : 0 < G.m := by linarith only [hg.2.1, hg.2.2.2.2.1]
  have hn : G.m < 1 := by linarith only [hg.2.1, hg.2.2.2.2.2.1]
  have he : w * coeff G ≤ harmonicRate G.x G.y G.m w (spread G) := by
    rw [← hw]
    exact harmonic_estimate hg.1 hm hn
  rw [C.shift G a b t l k hg hw hx hy]
  refine le_trans ?_ (C.zeroOld G a b t l k hg hw)
  refine le_trans ?_ (C.move G t l k (t-p) hg hw (fun z h => sub_le_sub_left (hz z h) t))
  refine le_trans ?_ (C.field G _ hg hw (sub_pos.mpr ht) (fun _ _ => gate_cover hg))
  rw [mul_comm w, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.le)

theorem compare_step (C : ChainRules w) {G : SectorGate} {p : Path}
    (hs : Fits w p G.x) (hg : Legal G) (hw : G.w = w) {r b M t k : ℝ}
    (hp : Fed p b) (hb : b ≤ M) (hpass : Pass G M r t)
    (hpoint : CommonPoint G b r k) (hk : k < t) :
    SwapBound (C.cost p M) (C.cost (.node p G r) t)
      (w * (t-k) * coeff G) (w * (M-b) * log 2) := by
  have hmass : mass G.x w ≤ w := (mass_bounds (hw ▸ hg.1)).2
  have bound : (M-b) * (mass G.x w * log 2) ≤ w * (M-b) * log 2 := by
    rw [← mul_assoc, mul_comm w]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hb))
      (Real.log_nonneg (by norm_num))
  refine ⟨_, ?_, add_le_add_right ((C.cap p G r b M t hs hg hw hp hb).trans bound) _⟩
  rw [exchange_outputs (C.attachD p G r b M t hs hg hw) hpass]
  exact add_le_add (fresh_lower C hg hw hpoint hk) (C.retain p G r b M t hs hg hw)

def qPath (β : ℝ) :=
  Path.node (single (fwd (1/16)) 0 0) (bwd (1/16) β) 0

theorem q_chain (C : ChainRules ((1/16)^3)) {β : ℝ} (hβ : β = 1/4 ∨ β = 19/64) :
    (1/16)^3 * qRef β ≤ C.cost (qPath β) (qHeight β) := by
  obtain ⟨hs,_,hb,hf,hr⟩ := layoutQ hβ
  have hheight : 0 < qHeight β ∧ 0 < diffHeight β ∧
      qHeight β ≤ ((bwd (1/16) β).m - 2*(bwd (1/16) β).e) * diffHeight β := by
    rcases hβ with rfl | rfl <;> norm_num [diffHeight, qHeight, leftMin, backMin, bwd]
  have h₁ := fresh_lower C hf rfl
    (common_point (a := 0) (b := 0) (p := 0) le_rfl (by simp)) hheight.2.1
  have fit : Fits ((1/16)^3) (single (fwd (1/16)) 0 0) (bwd (1/16) β).x :=
    ⟨rfl,hf,rfl,rfl⟩
  have fed : Fed (single (fwd (1/16)) 0 0) 0 :=
    ⟨0, le_rfl, pass_left le_rfl (by simp)⟩
  have h₂ := swap_step (compare_step C fit hr rfl fed hheight.2.1.le
    (pass_left (b := 0) hheight.2.1.le (by simpa using hheight.2.2))
    (common_point le_rfl (p := 0) (by simp)) hheight.1)
  rw [fwd_coeff hs, sub_zero] at h₁
  rw [bwd_coeff hs hb, sub_zero, sub_zero] at h₂
  unfold qRef qPath
  unfold diffHeight at h₁ h₂
  linarith only [h₁, h₂]

def acF := fwd (1/128)
def acB := bwd (1/128) (1/4)
def path₁ := single acF 3 3
def path₂ := Path.node path₁ acB side
def path₃ := Path.node path₂ acF (5/8)
def path₄ := Path.node path₃ acB 0

set_option maxHeartbeats 1400000 in
theorem ac_chain (C : ChainRules ((1/128)^3)) :
    (1/128)^3 * acRef ≤ C.cost path₄ (1/4) := by
  obtain ⟨hs,_,hb,hf,hr⟩ := layoutAC
  change Legal acF at hf
  change Legal acB at hr
  have fit₁ : Fits ((1/128)^3) path₁ acB.x := ⟨rfl,hf,rfl,rfl⟩
  have fit₂ : Fits ((1/128)^3) path₂ acF.x := ⟨fit₁,hr,rfl,rfl⟩
  have fit₃ : Fits ((1/128)^3) path₃ acB.x := ⟨fit₂,hf,rfl,rfl⟩
  have heights : 0 ≤ side ∧ side ≤ 3 ∧ 5/8 ≤ cap₂ ∧ 0 ≤ cap₃ ∧
      3 < want₁ ∧ cap₂ ≤ want₂ ∧ cap₃ ≤ want₃ ∧
      peak₂ < want₂ ∧ peak₃ < want₃ ∧ peak₄ < 1/4 := by
    norm_num [cap₃, cap₂, peak₄, peak₃, peak₂, want₁, want₂, want₃,
      side, g, vHigh, v, u, backMin, leftMin]
  obtain ⟨_,hs3,h52,h03,h1,h2,h3,k2,k3,k4⟩ := heights
  have vlo : acB.m - 2*acB.e = v := by norm_num [acB,bwd,v,backMin]
  have vhi : acB.m + 2*acB.e = vHigh := by norm_num [acB,bwd,vHigh,v,backMin]
  have ulo : acF.m - 2*acF.e = u := by norm_num [acF,fwd,u,leftMin]
  have uhi : acF.m + 2*acF.e = 1-u := by norm_num [acF,fwd,u,leftMin]
  have fed₁ : Fed path₁ 3 := ⟨3, le_rfl, pass_left le_rfl (by simp)⟩
  have fed₂ : Fed path₂ cap₂ := ⟨3, fed₁, pass_left hs3 (by rw [vlo]; exact le_rfl)⟩
  have fed₃ : Fed path₃ cap₃ := ⟨cap₂, fed₂, pass_left h52 (by rw [ulo]; exact le_rfl)⟩
  have h₁ := fresh_lower C hf rfl (common_point (a := 3) (b := 3) le_rfl (by simp)) h1
  have h₂ := swap_step (compare_step C fit₁ hr rfl fed₁ h1.le
    (pass_left (hs3.trans h1.le) (by
      rw [vlo]; norm_num [want₁,want₂,want₃,side,g,vHigh,v,u,leftMin,backMin]))
    (common_point hs3 (by rw [vhi]; exact le_rfl)) k2)
  have h₃ := swap_step (compare_step C fit₂ hf rfl fed₂ h2
    (pass_left (h52.trans h2) (by rw [ulo]; norm_num [want₂,want₃,u,v,leftMin,backMin]))
    (common_point h52 (by rw [uhi]; exact le_rfl)) k3)
  have h₄ := swap_step (compare_step C fit₃ hr rfl fed₃ h3
    (pass_left (h03.trans h3) (by rw [vlo]; norm_num [want₃,v,backMin]))
    (common_point h03 (by rw [vhi]; simp [peak₄])) k4)
  have hf' : coeff acF = outward (1/128) := fwd_coeff hs
  have hb' : coeff acB = returning (1/128) (1/4) := bwd_coeff hs hb
  rw [hf'] at h₁ h₃
  rw [hb'] at h₂ h₄
  unfold acRef chain
  unfold path₄ path₃ path₂ path₁
  simp only [path₃, path₂, path₁] at h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

end
end Rise
