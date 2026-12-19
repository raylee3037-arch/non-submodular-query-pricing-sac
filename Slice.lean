import LimitPrice

/-! Small angular intervals with explicit aspect ratios. -/
namespace Rise
noncomputable section
open Real
variable {s x k γ loss u' Δ : ℝ} {d : Way} {D : Patch s}

theorem mass_99 (hs : Narrow s) (hs' : s ≤ 1/128) (d : Way) (hk : 0 < k)
    (hl : 0 ≤ x) (hr : x ≤ 4) (hb : k ≤ 1) :
    99/100*(s*k) ≤ localMass s d x k := by
  have hx := (edge_bounds hs d).2.2.2.2.2
  have ha : |originS s d+x| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hu : |s*(originS s d+x)|+s*k ≤ 5/128 := by
    rw [abs_mul,abs_of_pos hs.1]
    linarith [mul_le_mul_of_nonneg_left ha hs.1.le,mul_le_mul_of_nonneg_left hb hs.1.le]
  have hm : invMass (|s*(originS s d+x)|+s*k) ≤ 100/99 := by
    refine (inv_increases (y := 5/128) ?_).trans ((mass_bound _).trans ?_)
    · rwa [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_pos hs.1 hk).le)]
    · norm_num [upperMassFactor]
  refine le_trans ?_ (mass_bounds (mul_pos hs.1 hk)).1
  rw [le_div_iff₀ (invMass_positive _)]
  linarith only [mul_le_mul_of_nonneg_left hm (mul_pos hs.1 hk).le]

theorem min_portion (hs : Narrow s) (D : Patch s) (d : Way) : portion s d ≤ D.m d := by
  obtain ⟨hl,hu,he⟩ := patch_weight d D hs
  have hh := (edge_bounds hs d).1
  have hx := D.left
  have hr := D.pr
  rw [portion,sub_le_comm,le_div_iff₀ (by linarith : 0 < edgeB s d)]
  have h₁ := mul_pos (show 0 < D.m d by linarith) (D.pos.trans_le hx)
  have h₂ := mul_nonneg (show 0 ≤ 1-D.m d by linarith)
    (show 0 ≤ D.y d - (edgeB s d-D.r) by
      cases d <;> simp only [Patch.y,edgeY] <;> linarith)
  have h₃ := mul_pos (show 0 < D.m d by linarith) hr
  unfold Patch.z at he
  linarith only [he,h₁,h₂,h₃]

def aspect : Way → ℝ | .go => 11/10 | .back => 10/3

theorem aspect_data (hs : Narrow s) (D : Patch s) (d : Way) :
    0 < aspect d ∧ 6/25 ≤ D.m d ∧ 1-D.m d ≤ 99/100*aspect d*D.m d := by
  have hl := min_portion hs D d
  cases d
  · rw [(portions s).1] at hl
    rw [aspect]
    exact ⟨by norm_num,by linarith [(frac_bounds hs).1],by linarith [(frac_bounds hs).1]⟩
  · rw [(portions s).2] at hl
    rw [aspect]
    exact ⟨by norm_num,by linarith [(frac_bounds hs).2.2.1],by linarith [(frac_bounds hs).2.2.1]⟩

theorem patch_sharp (hs : Narrow s) (hs' : s ≤ 1/128) (D : Patch s) (d : Way) :
    0 < D.a d ∧ D.a d ≤ s*D.k ∧ 0 < D.b d ∧
    (1-D.m d)*(D.a d/D.b d) ≤ D.m d*(aspect d*D.k/D.r) := by
  obtain ⟨hx,hu,hy,hv,_,_,_,hr⟩ := patch_coords d D hs
  have ha := (localMass_bounds hs d D.pos hx.le (by linarith) (by linarith [D.size])).2
  have hb := mass_99 hs hs' d D.pr (show 0 ≤ D.y d by linarith) hv (by linarith)
  have hb' : 0 < D.b d := mass_positive (mul_pos hs.1 D.pr)
  obtain ⟨hγ,hm,hk⟩ := aspect_data hs D d
  have hp := (patch_weight d D hs).2.1
  change D.a d ≤ _ at ha
  change 99/100*(s*D.r) ≤ D.b d at hb
  have hmk : 0 < D.m d*aspect d*D.k :=
    mul_pos (mul_pos (by linarith) hγ) D.pos
  refine ⟨mass_positive (mul_pos hs.1 D.pos), ha, hb', ?_⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hb' D.pr]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 1-D.m d by linarith)) D.pr.le
  have h₂ := mul_le_mul_of_nonneg_right hk (mul_pos (mul_pos hs.1 D.pos) D.pr).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hb hmk.le]

theorem small_oscillation (hs : Narrow s) {l j : ℝ}
    (hl : AllowedWeight D d l) (hj : AllowedWeight D d j) :
    log (l/j) ≤ 64*D.r ∧ log ((1-l)/(1-j)) ≤ 64*D.r := by
  obtain ⟨hm,hn,_⟩ := patch_weight d D hs
  have h := sigma_band (mul_pos (by norm_num : (0:ℝ) < 2) D.pr).le hm hn
    (by linarith [D.limit,(small_square hs).2])
    (weight_enclosure d D hs hl) (weight_enclosure d D hs hj)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem sharp_fraction {a b r m q : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hm : 6/25 ≤ m) (hn : m ≤ 7/8) (hq : 0 ≤ q)
    (hc : (1-m)*(a/b) ≤ m*q) (hs : q+140*r ≤ 1) (hd : 0 < Δ) :
    (1-(q+140*r))*Δ*a*log 2 ≤
      (m-2*r)*Δ * (m/a+(1-m)/b)⁻¹ * max (log 2-64*r) 0 := by
  have hm' : 0 < m := by linarith
  have hn' : 0 < 1-m := by linarith
  have hl : 0 < log 2 := by linarith [log2_range.1]
  have hh : 0 ≤ 1-q-12*r := by linarith
  have ht : 0 ≤ 1-128*r := by linarith
  have h₁ : (1-q-12*r)*a ≤ (m-2*r)*(m/a+(1-m)/b)⁻¹ := by
    have hx : (1-q-12*r)*(m+(1-m)*(a/b)) ≤ m-2*r := by
      linarith only [mul_le_mul_of_nonneg_left hc hh,mul_le_mul_of_nonneg_right hm hr.le,
        mul_nonneg (mul_nonneg hm'.le hq) (show 0 ≤ q+12*r by positivity),hr]
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < m/a+(1-m)/b)]
    convert hx using 1
    field_simp
  have h₂ : (1-128*r)*log 2 ≤ max (log 2-64*r) 0 := by
    apply le_trans _ (le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_left log2_range.1.le hr.le]
  have h₃ : 1-(q+140*r) ≤ (1-q-12*r)*(1-128*r) := by
    nlinarith [mul_nonneg hq hr.le,sq_nonneg r]
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (le_max_right (log 2-64*r) 0) hd.le),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mul_nonneg hh ha.le) hd.le),
    mul_le_mul_of_nonneg_right h₃ (mul_pos (mul_pos ha hl) hd).le]

def patchLoss (D : Patch s) (d : Way) := aspect d*D.k/D.r + 140*D.r

theorem precise_reference (M : PairModel d D) (hs : Narrow s) (hs' : s ≤ 1/128)
    (g : Beam) (hd : 0 < Δ) (hloss : patchLoss D d ≤ 1) :
    (1-patchLoss D d)*Δ*D.a d*log 2 ≤ M.cost (g.lowerBy Δ) g g := by
  obtain ⟨hx,hy,hz⟩ := point_for_patch (D := D) d hs g hd
  obtain ⟨hw,_,h₁,h₂⟩ := patch_width d D hs
  obtain ⟨hl,hu,_⟩ := patch_weight d D hs
  obtain ⟨ha,_,hb,hb'⟩ := patch_sharp hs hs' D d
  obtain ⟨hq,hm,_⟩ := aspect_data hs D d
  have hp : 0 < (D.m d-2*D.r)*Δ :=
    mul_pos (by linarith [D.limit,(small_square hs).2]) hd
  rw [M.reindex _ _ _ _ hx hy]
  refine le_trans ?_ (M.zeroOld _ _ _ _)
  rw [M.translate]
  refine le_trans ?_ (M.mask _ _ (level ((D.m d-2*D.r)*Δ)) _ (by simpa using hz))
  refine le_trans ?_ (M.field _ (64*D.r) hp hw h₁ h₂ (by linarith) (by linarith)
    (fun _ _ => patch_cover d D hs) (fun _ _ => small_oscillation hs))
  exact sharp_fraction ha hb D.pr hm hu (div_pos (mul_pos hq D.pos) D.pr).le hb' hloss hd

theorem edge_step {P O : Ledger s} {r : ℝ} (E : Link P O d r)
    (hs : Narrow s) (hs' : s ≤ 1/128) (hloss : patchLoss D d ≤ 1)
    (hd : 0 < Δ) {f g : Beam} (hf : P.fed f) (t : Beam)
    (hL : WithinPatch D [f] g Δ)
    (hy : ∀ y, band (D.y d) D.r y → r ≤ g y)
    (hz : ∀ z, band D.z (D.w d) z → g z ≤ t (edgeC s-z)) :
    P.charge [g] ≤ O.charge [t]+patchLoss D d*Δ*(s*D.k)*log 2 := by
  have B := E.copies [f] t D g
  have hcost := (B.restrictOutput hz).trans B.zeroBlock
  rw [← B.reindex hy,B.product] at hcost
  have S := E.swap [f] D g Δ
  have h₀ := precise_reference (E.reference D) hs hs' g hd hloss
  have h₁ := (patch_sharp hs hs' D d).2.1
  have hh : 0 ≤ patchLoss D d := add_nonneg
    (div_pos (mul_pos (aspect_data hs D d).1 D.pos) D.pr).le (by linarith [D.pr])
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ patchLoss D d*Δ*log 2 from
    mul_nonneg (mul_nonneg hh hd.le) (by linarith [log2_range.1]))
  have h₃ : P.charge [f] = 0 := P.free _ (by simpa using hf)
  have h₄ : P.charge [g] ≤ P.charge [g,f] := P.mono _ _ (by simp)
  linarith only [hcost,S.cap hd hL,S.zeroRef,patch_exchange S,h₀,h₂,h₃,h₄]

end
end Rise
