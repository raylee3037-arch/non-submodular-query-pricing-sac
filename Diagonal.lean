import Physical

/-!
The repeated leaf. Only the independent comparison has four Link experiments.
The actual diagonal, and the removable term in the difference, need only
forward supply. No sufficiency of an unsupplied certificate is used here.
-/
namespace Rise
noncomputable section
open Slot Real

variable {s h b c t : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]

/-- An instance of the mask upper bound. Only the interval [0,2k]
can have a positive deficit, and the shortfall there is bounded by a. -/
def XCap (P : Ledger s) :=
  ∀ (f : Beam) (t k a : ℝ), P.fed f → 0 < k → k ≤ s^2 → 0 ≤ a →
    (∀ x, inside s x → t ≤ f x+a) →
    (∀ x, inside s x → 2*k < x → t ≤ f x) →
    P.charge [level t] ≤ a * localMass s .go k k * log 2

/-- Identification of a ledger with the specified binary X term.
Both fields refer to ordinary vertical taps, at every height. -/
structure OnTerm (T : Terms A s (1/4)) (z : A false X) (P : Ledger s) : Prop where
  identify : ∀ t, P.charge [level t] = T.fee z t
  vertical : ∀ t, P.fed (level t) → T.tap z t

def joined (T : Terms A s (1/4)) (h : ℝ) := h*unitK s + debt T h

/-- Generic SAC data in this sector family. The last two fields describe
the total bill, including the independent leaf, before subtracting its cost. -/
structure Angular (T : Terms A s (1/4)) where
  chains : ChainRules (s^3)
  copies : Products T chains
  forward : ∀ h b c (w₁ w₂ : A false W), T.tap w₁ b → T.tap w₂ c → Route s h b c
  name : ∀ h b c w₁ w₂ p q,
    OnTerm T (core T h w₁ w₂) (forward h b c w₁ w₂ p q).last
  cap : ∀ h b c w₁ w₂ p q, XCap (forward h b c w₁ w₂ p q).last
  separate : ∀ h b, Independent s h b 0
  separateName : ∀ h b, OnTerm T (core T h (T.leaf W 2 b) (T.leaf W 0 0))
    (separate h b).last
  -- 6.19 (enlarge a list by the stronger tap), 6.23(iii) (convex total value).
  order : ∀ a b, 0 ≤ a → a ≤ b → joined T a ≤ joined T b
  convex : ∀ a b u v, 0 ≤ a → 0 ≤ b → 0 ≤ u → 0 ≤ v → u+v=1 →
    joined T (u*a+v*b) ≤ u*joined T a + v*joined T b

variable {T : Terms A s (1/4)}

def diagRoute (D : Angular T) (h : ℝ) :=
  D.forward h 0 0 _ _ (T.at_leaf W 0 0) (T.at_leaf W 0 0)

theorem diag_fee (D : Angular T) (h : ℝ) :
    (diagRoute D h).last.charge [level (1/4)] = debt T h :=
  (D.name h 0 0 _ _ (T.at_leaf W 0 0) (T.at_leaf W 0 0)).identify _

theorem debt_nonneg (D : Angular T) (h : ℝ) : 0 ≤ debt T h := by
  rw [← diag_fee D]
  exact Ledger.nonneg _ _

def lowerThird (E : Route s h b c) {a : ℝ} (ha : a ≤ h) : Route s a b c where
  root := E.root
  first := E.first
  second := E.second
  third := E.third
  last := E.last
  rootSupply := E.rootSupply
  gate₁ := E.gate₁
  gate₂ := E.gate₂
  gate₃ := fun g hg hr => E.gate₃ g hg (fun y hy => (hr y hy).trans ha)
  gate₄ := E.gate₄

theorem debt_free (D : Angular T) (hs : Narrow s) (hh : critical s ≤ h) :
    debt T h = 0 := by
  have ht : 1/4 ≤ fourHeight s (critical s) 0 0 :=
    not_lt.mp (mt (height_iff hs).mp (lt_irrefl _))
  obtain ⟨hl,hu⟩ := critical_bounds hs
  have hfree : (diagRoute D h).last.fed (level (1/4)) :=
    route_floor hs (lowerThird (diagRoute D h) hh) (by linarith) hu.le le_rfl
      (by norm_num) le_rfl (by norm_num) ht
  rw [← diag_fee D]
  apply Ledger.free
  simpa using hfree

def guardHeight (s h : ℝ) := endDeficit s h/(1-retFrac s)

theorem guard_data (hs : Narrow s) (hh : 1 ≤ h) (hu : h < critical s) :
    0 < guardHeight s h ∧ guardHeight s h ≤ 1/8 ∧
    fourHeight s h 0 (guardHeight s h) = 1/4 ∧
    fourHeight s h (guardHeight s h) 0 =
      1/4-(1-outFrac s*retFrac s)*endDeficit s h ∧
    fourHeight s h (guardHeight s h) 0 < 1/4 := by
  obtain ⟨hl,hr,hv,hv'⟩ := frac_bounds hs
  obtain ⟨hg,hg'⟩ := gain_bounds hs
  have hp : 0 < 1-retFrac s := by linarith
  have hd : 0 < endDeficit s h := mul_pos (by linarith) (sub_pos.mpr hu)
  have hd' : endDeficit s h ≤ 13/100*(1/3) :=
    mul_le_mul hg' (by linarith [(critical_bounds hs).2]) (sub_pos.mpr hu).le (by norm_num)
  have he : (1-retFrac s)*guardHeight s h = endDeficit s h := mul_div_cancel₀ _ hp.ne'
  have hq : 0 < 1-outFrac s*retFrac s := by
    nlinarith [mul_le_mul hr hv' (by linarith) (by norm_num)]
  have ht : fourHeight s h (guardHeight s h) 0 =
      1/4-(1-outFrac s*retFrac s)*endDeficit s h := by
    rw [height_identity hs]
    linear_combination outFrac s*retFrac s*he
  refine ⟨div_pos hd hp,(div_le_iff₀ hp).mpr (by linarith),?_,ht,by
    rw [ht]; exact sub_lt_self _ (mul_pos hq hd)⟩
  rw [height_identity hs]
  linarith only [he]

theorem cancel_guard (D : Angular T) (hs : Narrow s) (hh : 1 ≤ h) (hu : h < critical s) :
    let w := T.leaf W 0 0
    let z := T.leaf W 2 (guardHeight s h)
    T.tap (core T h (w+z) z) (1/4) := by
  obtain ⟨hg,hr,ht,_⟩ := guard_data hs hh hu
  have hw := T.at_leaf W 0 0
  have hz := T.at_leaf W 2 (guardHeight s h)
  have hp := T.add hw (T.lower hz hg.le)
  exact (D.name h _ _ _ _ hp hz).vertical _ (route_floor hs _ hh
    (hu.trans (critical_bounds hs).2).le le_rfl (by norm_num) hg.le hr ht.ge)

theorem two_copy_gap (D : Angular T) (hs : Narrow s) (hh : 1 ≤ h) (hu : h < critical s) :
    (D.separate h (guardHeight s h)).last.charge [level (1/4)] ≤ 2*debt T h := by
  let f : Floors := ⟨3,3,h,0⟩
  let x := T.leaf X 0 3
  let y := T.leaf Y 0 3
  let a := T.leaf Y 1 h
  let w := T.leaf W 0 0
  let z := T.leaf W 2 (guardHeight s h)
  have hr := control_ready T f (b := guardHeight s h) (guard_data hs hh hu).1.le
  have hc : T.both (repeated T x y a w) (repeated T x y a (w+z)) (1/4) ≤
      debt T h + debt T h := by
    have cmp := D.copies.zeroBlock f twiceExpr (1/4) (guardHeight s h)
    rw [← D.copies.reindex f twiceExpr (1/4) _ hr, D.copies.product] at cmp
    exact cmp
  have hd := (T.subtract _ _ _).trans hc
  have hb : T.tap (turn T (turn T x y (w+z)) a z) (1/4) := cancel_guard D hs hh hu
  rw [difference_expand, T.remove hb] at hd
  rw [(D.separateName h _).identify,two_mul]
  exact hd

theorem debt_positive_near (D : Angular T) (hs : Narrow s) (hh : 1 ≤ h) (hu : h < critical s) :
    0 < debt T h := by
  have hp := route_positive hs (D.separate _ _) (guard_data hs hh hu).2.2.2.2
  linarith only [hp,two_copy_gap D hs hh hu]

theorem debt_convex (D : Angular T) {a b l m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (he : l+m = 1) :
    debt T (l*a+m*b) ≤ l*debt T a+m*debt T b := by
  have h₀ := D.convex _ _ _ _ ha hb hl hm he
  unfold joined at h₀
  linarith only [h₀]

theorem debt_chord (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) (hl : h ≤ b)
    (hu : b ≤ critical s) (hp : h < critical s) :
    debt T b ≤ ((critical s-b)/(critical s-h))*debt T h := by
  have hc : 0 ≤ critical s := by linarith
  have hd : 0 < critical s-h := by linarith
  let l := (critical s-b)/(critical s-h)
  let m := (b-h)/(critical s-h)
  have h₁ : 0 ≤ l := div_nonneg (sub_nonneg.mpr hu) hd.le
  have h₂ : 0 ≤ m := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h₃ : l+m = 1 := by unfold l m; rw [← add_div,sub_add_sub_cancel, div_self hd.ne']
  have h₄ : l*h + m*critical s = b := by
    unfold l m
    field_simp
    ring
  have hh' := debt_convex D hh hc h₁ h₂ h₃
  rw [h₄,debt_free D hs le_rfl,mul_zero,add_zero] at hh'
  exact hh'

theorem debt_positive (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) (hu : h < critical s) :
    0 < debt T h := by
  rcases le_total 1 h with hl|hl
  · exact debt_positive_near D hs hl hu
  have hc : 1 < critical s := by linarith [(critical_bounds hs).1]
  have hp := debt_positive_near D hs (h := 1) le_rfl hc
  by_contra! hn
  exact (not_lt.mpr ((debt_chord D hs hh hl hc.le hu).trans
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_pos.mpr hc).le (sub_pos.mpr hu).le) hn))) hp

theorem cutoff (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) :
    (0 < debt T h ↔ h < critical s) ∧ (debt T h = 0 ↔ critical s ≤ h) := by
  rcases lt_or_ge h (critical s) with hl|hl
  · exact ⟨iff_of_true (debt_positive D hs hh hl) hl,
      iff_of_false (debt_positive D hs hh hl).ne' (not_le.mpr hl)⟩
  · exact ⟨iff_of_false (by rw [debt_free D hs hl]; exact lt_irrefl _) (not_lt.mpr hl),
      iff_of_true (debt_free D hs hl) hl⟩

end
end Rise
