import Critical

/-!
One-way supply uses only arithmetic at a common affine point. A converse
uses the additional independent-link experiments on the four edges.
-/
namespace Rise
noncomputable section
open Real

variable {s p r h b c σ : ℝ} {d : Way} {P O : Ledger s}

def Transmits (P O : Ledger s) (d : Way) (r : ℝ) :=
  ∀ g : Beam, P.fed g → (∀ y, inside s y → g (edgeY s d y) ≤ r) → O.fed (g.flip (edgeC s))

theorem propagate_line (hs : Narrow s) (E : Transmits P O d r) (hl : P.fed ⟨p,σ⟩)
    (hslope : (r-p)/edgeB s d ≤ σ)
    (hr : match d with | .go => p ≤ r | .back => r ≤ p) :
    O.fed ⟨mixAt s d p r,(p-r)/edgeB s d⟩ := by
  have hB : 0 < edgeB s d := by linarith [(edge_bounds hs d).1]
  have ha : P.fed (segment s d p r) := by
    apply P.weaken _ _ hl
    intro x hx
    exact add_le_add_right (mul_le_mul_of_nonneg_right hslope hx.1) _
  have hb : ∀ y, inside s y → segment s d p r (edgeY s d y) ≤ r := by
    intro y hy
    have he := segment_right hs d p r
    have h₁ : ((r-p)/edgeB s d) * (edgeY s d y-edgeB s d) ≤ 0 := by
      cases d
      · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hr) hB.le)
          (by simp only [edgeY]; linarith [hy.1])
      · exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hB.le)
          (by simp only [edgeY]; linarith [hy.1])
    simp only [segment,Beam.eval] at he ⊢
    linarith only [he,h₁]
  have hz := E _ ha hb
  unfold Beam.flip at hz
  rw [segment_out] at hz
  simpa only [segment,← neg_div, neg_sub] using hz

structure Route (s h b c : ℝ) where
  root : Ledger s
  first : Ledger s
  second : Ledger s
  third : Ledger s
  last : Ledger s
  rootSupply : root.fed (level 3)
  gate₁ : Transmits root first .go 3
  gate₂ : Transmits first second .back b
  gate₃ : Transmits second third .go h
  gate₄ : Transmits third last .back c

def endSlope (s h b c : ℝ) := (threeHeight s h b-c)/edgeB s .back

theorem mid_bounds (hs : Narrow s) (hb : 0 ≤ b) (hb' : b ≤ 1/8) :
    18/25 ≤ twoHeight s b ∧ twoHeight s b ≤ 7/8 := by
  obtain ⟨_,_,hv,hv'⟩ := frac_bounds hs
  rw [two_height]
  constructor <;> nlinarith

theorem third_bounds (hs : Narrow s) (hh : 1 ≤ h) (hu : h ≤ 4/3)
    (hb : 0 ≤ b) (hb' : b ≤ 1/8) :
    18/25 ≤ threeHeight s h b ∧ threeHeight s h b ≤ 4/3 := by
  obtain ⟨hl,hr⟩ := mid_bounds hs hb hb'
  obtain ⟨ha,hz,_⟩ := frac_bounds hs
  rw [three_height]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ outFrac s by linarith) (sub_nonneg.mpr hl),
      mul_nonneg (show 0 ≤ 1-outFrac s by linarith) (show 0 ≤ h-18/25 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ outFrac s by linarith) (show 0 ≤ 4/3-twoHeight s b by linarith),
      mul_nonneg (show 0 ≤ 1-outFrac s by linarith) (sub_nonneg.mpr hu)]

theorem route_supply (hs : Narrow s) (E : Route s h b c) (hh : 1 ≤ h) (hu : h ≤ 4/3)
    (hb : 0 ≤ b) (hb' : b ≤ 1/8) (_hc : 0 ≤ c) (hc' : c ≤ 1/8) :
    E.last.fed ⟨fourHeight s h b c,endSlope s h b c⟩ ∧ 1/3 ≤ endSlope s h b c := by
  obtain ⟨h₂,h₂'⟩ := mid_bounds hs hb hb'
  have h₃ := (third_bounds hs hh hu hb hb').1
  have hl : 2 ≤ edgeB s .go := by simp [edgeB, sq_nonneg]
  have hp : 0 < edgeB s .go := by linarith
  have h₁ : E.first.fed ⟨mixAt s .go 3 3, 0⟩ := by
    simpa only [sub_self, zero_div] using propagate_line hs E.gate₁ (p := 3) (σ := 0)
      E.rootSupply (by simp) le_rfl
  have he : mixAt s .go 3 3 = 3 := by unfold mixAt; ring
  have ha : E.second.fed ⟨twoHeight s b,(3-b)/edgeB s .back⟩ := by
    have hh₂ := propagate_line hs E.gate₂ h₁ (by rw [he,edgeB]; linarith) (by
      change b ≤ mixAt s .go 3 3
      linarith)
    unfold twoHeight
    rw [he] at *
    exact hh₂
  have hsl : (h-twoHeight s b)/edgeB s .go ≤ 1/3 := by
    rw [div_le_iff₀ hp]
    linarith
  have hL : 1/3 ≤ (3-b)/edgeB s .back := by rw [edgeB]; linarith
  have hg : E.third.fed ⟨threeHeight s h b,(twoHeight s b-h)/edgeB s .go⟩ :=
    propagate_line hs E.gate₃ ha (hsl.trans hL) (show twoHeight s b ≤ h by linarith)
  have hR : 1/3 ≤ endSlope s h b c := by unfold endSlope; rw [edgeB]; linarith
  have hneg : (c-threeHeight s h b)/edgeB s .back ≤ (twoHeight s b-h)/edgeB s .go := by
    rw [← neg_sub (threeHeight s h b),neg_div,← neg_sub h,neg_div]
    exact neg_le_neg (hsl.trans hR)
  exact ⟨propagate_line hs E.gate₄ hg hneg (show c ≤ threeHeight s h b by linarith),hR⟩

theorem route_floor (hs : Narrow s) (E : Route s h b c) (hh : 1 ≤ h) (hu : h ≤ 4/3)
    (hb : 0 ≤ b) (hb' : b ≤ 1/8) (hc : 0 ≤ c) (hc' : c ≤ 1/8)
    {t : ℝ} (ht : t ≤ fourHeight s h b c) : E.last.fed (level t) := by
  obtain ⟨ha,hr⟩ := route_supply hs E hh hu hb hb' hc hc'
  apply E.last.weaken _ _ ha
  intro x hx
  rw [level_eval]
  exact ht.trans (le_add_of_nonneg_right (mul_nonneg (by change 0 ≤ endSlope s h b c; linarith) hx.1))

/-- Exact fresh tap increment on an inner interval is enough to start the induction. -/
def FreshAt (P : Ledger s) (p : ℝ) :=
  ∀ (f : Beam) (k a : ℝ), 0 < k → k ≤ s^2 → 0 < a →
    (∀ x, 0 ≤ x → x ≤ 2*k → p+a ≤ f x) →
    a * localMass s .go k k * log 2 ≤ P.charge [f]

theorem fresh_strict (hs : Narrow s) (hp : FreshAt P p) : StrictAt P p := by
  intro f hf
  rw [eval_zero] at hf
  let a := (f.base-p)/2
  have ha : 0 < a := by unfold a; linarith
  have hu : 0 < 2*(|f.slope|+1) := by positivity
  let k := min (s^2) (a/(2*(|f.slope|+1)))
  have hk : 0 < k := lt_min (small_square hs).1 (by positivity)
  have hm : k ≤ s^2 := min_le_left _ _
  have hl : k*(2*(|f.slope|+1)) ≤ a := (le_div_iff₀ hu).mp (min_le_right _ _)
  have hx : ∀ x, 0 ≤ x → x ≤ 2*k → p+a ≤ f x := by
    intro x hx hx'
    have h := mul_le_mul_of_nonneg_right (neg_abs_le f.slope) hx
    have ht := mul_le_mul_of_nonneg_left hx' (abs_nonneg f.slope)
    have he : p+2*a = f.base := by unfold a; ring
    unfold Beam.eval
    linarith only [h,ht,hl,he,hk]
  have hh : 0 < localMass s .go k k := mass_positive (mul_pos hs.1 hk)
  exact lt_of_lt_of_le (mul_pos (mul_pos ha hh) (by linarith [log2_range.1]))
    (hp f k a hk hm ha hx)

structure Independent (s h b c : ℝ) extends Route s h b c where
  fresh : FreshAt root 3
  link₁ : Link root first .go 3
  link₂ : Link first second .back b
  link₃ : Link second third .go h
  link₄ : Link third last .back c

theorem route_strict (hs : Narrow s) (E : Independent s h b c) :
    StrictAt E.last (fourHeight s h b c) :=
  advance E.link₄ hs (advance E.link₃ hs (advance E.link₂ hs
    (advance E.link₁ hs (fresh_strict hs E.fresh))))

theorem route_positive (hs : Narrow s) (E : Independent s h b c) {t : ℝ}
    (ht : fourHeight s h b c < t) : 0 < E.last.charge [level t] :=
  route_strict hs E _ (by rwa [level_eval])

end
end Rise
