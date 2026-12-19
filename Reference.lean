import Arc

/-!
Fresh reference comparison from SAC 6.23, 6.24, 14.3.
All intervals and tap positions here are inputs. No deficit estimate
for unequal floors is included in the interface.
-/
namespace Rise
noncomputable section
open Real
variable {s : ℝ} {d : Way} {D : Patch s}

structure PairModel (d : Way) (D : Patch s) where
  cost : Beam → Beam → Beam → ℝ
  shifted : Beam → Beam → Beam → Beam → ℝ
  -- Add a fresh independent input to each of the two leaves.
  reindex : ∀ (f g t a : Beam), (∀ x, band D.x D.k x → f x ≤ a x) →
    (∀ y, band (D.y d) D.r y → g y ≤ a y) →
    cost f g t = shifted f g t a
  zeroOld : ∀ f g t a, cost a a t ≤ shifted f g t a
  translate : ∀ a t, cost a a t = cost (level 0) (level 0) (t.minus a)
  mask : ∀ (f g t u : Beam), (∀ z, band D.z (D.w d) z → t z ≤ u z) → cost f g t ≤ cost f g u
  field : ∀ h σ, 0 < h → 0 < D.w d →
    D.x+D.k < D.z-D.w d → D.z+D.w d < D.y d-D.r →
    0 < D.m d → 0 < 1-D.m d →
    (∀ x y, band D.x D.k x → band (D.y d) D.r y →
      band D.z (D.w d) (D.m d*x + (1-D.m d)*y)) →
    (∀ l j, AllowedWeight D d l → AllowedWeight D d j →
      log (l/j) ≤ σ ∧ log ((1-l)/(1-j)) ≤ σ) →
    h * (D.m d / D.a d + (1-D.m d) / D.b d)⁻¹ * max (log 2 - σ) 0 ≤
      cost (level 0) (level 0) (level h)

structure Fine (D : Patch s) (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/1024
  close : D.r ≤ η/16
  thin : D.k ≤ η * D.r

variable {η Δ : ℝ}

theorem mass_ratio (d : Way) (hs : Narrow s) (hf : Fine D η) :
    0 < D.a d ∧ D.a d ≤ s*D.k ∧ 0 < D.b d ∧ D.a d / D.b d ≤ 2*η := by
  obtain ⟨hx,hu,hy,hv,_,_,_,hr⟩ := patch_coords d D hs
  obtain ⟨ha,ha'⟩ := localMass_bounds hs d D.pos hx.le (by linarith) (by linarith [D.size])
  have hb := (localMass_bounds hs d D.pr (show 0 ≤ D.y d by linarith) hv (by linarith)).1
  change s*D.k/2 ≤ D.a d at ha
  change D.a d ≤ _ at ha'
  change s*D.r/2 ≤ D.b d at hb
  have hp : 0 < D.b d := lt_of_lt_of_le (half_pos (mul_pos hs.1 D.pr)) hb
  refine ⟨lt_of_lt_of_le (half_pos (mul_pos hs.1 D.pos)) ha, ha', hp, (div_le_iff₀ hp).mpr ?_⟩
  linarith only [ha', mul_le_mul_of_nonneg_left hf.thin hs.1.le,
    mul_le_mul_of_nonneg_left hb hf.pos.le]

theorem patch_oscillation (hs : Narrow s) (hf : Fine D η)
    {t j : ℝ} (ht : AllowedWeight D d t) (hj : AllowedWeight D d j) :
    log (t/j) ≤ 32*η ∧ log ((1-t)/(1-j)) ≤ 32*η := by
  obtain ⟨hl,hu,_⟩ := patch_weight d D hs
  have ht' := weight_enclosure d D hs ht
  have hj' := weight_enclosure d D hs hj
  apply sigma_band hf.pos.le hl hu (by linarith [hf.small]) <;>
    constructor <;> linarith [hf.close,hf.pos]

/-- Temperature difference between the requested line and the supporting point. -/
def lossRay (D : Patch s) (d : Way) (Δ : ℝ) : Beam :=
  ⟨Δ*(D.y d/(D.y d-D.x)-D.r), -Δ/(D.y d-D.x)⟩

theorem ray_eval (x : ℝ) :
    lossRay D d Δ x = Δ*((D.y d-x)/(D.y d-D.x)-D.r) := by
  simp only [lossRay, Beam.eval]
  ring

theorem point_for_patch (d : Way) (hs : Narrow s) (g : Beam) (hΔ : 0 < Δ) :
    let a := g.minus (lossRay D d Δ)
    (∀ x, band D.x D.k x → g.lowerBy Δ x ≤ a x) ∧
    (∀ y, band (D.y d) D.r y → g y ≤ a y) ∧
    (∀ z, band D.z (D.w d) z → (D.m d-2*D.r)*Δ ≤ g.minus a z) := by
  have hd := (patch_coords d D hs).2.2.2.2.2.2.1
  have hp : 0 < D.y d-D.x := by linarith
  have hr := mul_le_mul_of_nonneg_left hd D.pr.le
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h : (D.y d-x)/(D.y d-D.x)-D.r ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp]
      linarith only [hr,hx.1,D.size]
    rw [lower_eval, minus_eval, ray_eval]
    linarith only [mul_le_mul_of_nonneg_left h hΔ.le]
  · intro y hy
    have h : (D.y d-y)/(D.y d-D.x)-D.r ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hp]
      linarith only [hr,hy.1]
    rw [minus_eval,ray_eval]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hΔ.le h]
  · intro z hz
    have h : D.m d - 2*D.r ≤ (D.y d-z)/(D.y d-D.x)-D.r := by
      rw [le_sub_iff_add_le,le_div_iff₀ hp]
      have he : D.m d*(D.y d-D.x) = D.y d-D.z := div_mul_cancel₀ _ hp.ne'
      linarith only [hr,hz.2,he,(patch_width d D hs).2.1]
    rw [minus_eval,minus_eval,ray_eval]
    linarith only [mul_le_mul_of_nonneg_left h hΔ.le]

theorem harmonic_fraction {a b m r η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : 1/8 ≤ m) (hn : m ≤ 7/8) (he : 0 < η) (hs : η ≤ 1/1024)
    (hr : r ≤ η) (hh : a/b ≤ 2*η) :
    (1-32*η)*a ≤ (m-2*r) * (m/a+(1-m)/b)⁻¹ := by
  have hp : 0 < m := by linarith
  have hq : 0 < 1-m := by linarith
  have hw : 0 < m/a+(1-m)/b := by positivity
  have aux : (1-32*η)*(m+(1-m)*(a/b)) ≤ m-2*r := by
    have h₁ : (1-m)*(a/b) ≤ 2*η := by
      linarith only [hh,mul_pos hp (div_pos ha hb)]
    have h₂ : 0 ≤ 1-32*η := by linarith
    linarith only [hr,mul_le_mul_of_nonneg_left h₁ h₂,
      mul_le_mul_of_nonneg_left hm he.le, sq_nonneg η]
  rw [← div_eq_mul_inv, le_div_iff₀ hw]
  convert aux using 1
  field_simp

theorem full_fraction {a b m r η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : 1/8 ≤ m) (hn : m ≤ 7/8) (he : 0 < η) (hs : η ≤ 1/1024)
    (hr : r ≤ η) (hh : a/b ≤ 2*η) (hd : 0 < Δ) :
    (1-96*η)*Δ*a*log 2 ≤
      (m-2*r)*Δ * (m/a+(1-m)/b)⁻¹ * max (log 2-32*η) 0 := by
  have hh' := harmonic_fraction ha hb hm hn he hs hr hh
  have hl : 0 < log 2 := by linarith [log2_range.1]
  have hp : (1-64*η)*log 2 ≤ max (log 2-32*η) 0 := by
    apply le_trans _ (le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_left log2_range.1.le he.le]
  have hr' : 0 ≤ 1-32*η := by linarith
  have hx : (1-96*η) ≤ (1-32*η)*(1-64*η) := by nlinarith [sq_nonneg η]
  have h₁ := mul_le_mul_of_nonneg_right hx (mul_pos ha hl).le
  have h₂ := mul_le_mul_of_nonneg_left hp (mul_nonneg hr' ha.le)
  have h₃ := mul_le_mul_of_nonneg_right hh' (le_max_right (log 2-32*η) 0)
  linarith only [mul_le_mul_of_nonneg_right h₁ hd.le, mul_le_mul_of_nonneg_right h₂ hd.le,
    mul_le_mul_of_nonneg_right h₃ hd.le]

/-- Lower price expressed in units of the narrow *input*, not the output. -/
theorem reference_bound (M : PairModel d D) (hs : Narrow s)
    (hf : Fine D η) (g : Beam) (hd : 0 < Δ) :
    (1-96*η)*Δ*D.a d*log 2 ≤ M.cost (g.lowerBy Δ) g g := by
  obtain ⟨hx,hy,hz⟩ := point_for_patch (D := D) d hs g hd
  obtain ⟨hw,_,h₁,h₂⟩ := patch_width d D hs
  obtain ⟨hl,hu,_⟩ := patch_weight d D hs
  obtain ⟨ha,_,hb,hb'⟩ := mass_ratio d hs hf
  have hp : 0 < (D.m d-2*D.r)*Δ :=
    mul_pos (by linarith [hf.close,hf.small]) hd
  rw [M.reindex _ _ _ _ hx hy]
  refine le_trans ?_ (M.zeroOld _ _ _ _)
  rw [M.translate]
  refine le_trans ?_ (M.mask _ _ (level ((D.m d-2*D.r)*Δ)) _ (by simpa using hz))
  refine le_trans ?_ (M.field _ (32*η) hp hw h₁ h₂ (by linarith) (by linarith)
    (fun _ _ => patch_cover d D hs) (fun _ _ => patch_oscillation hs hf))
  exact full_fraction ha hb hl hu hf.pos hf.small (by linarith [hf.close,hf.pos]) hb' hd

end
end Rise
