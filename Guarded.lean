import Scale

/-!
A sharper numerical route. Replace only the left input of the last
gate. After the reference is read, a guarded shift of its right input
changes the difference but leaves the reference reading equivalent.
-/
namespace Rise
noncomputable section
open Slot Real

variable {s h p b M : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)} {C : ChainRules (s^3)}

def beforeLast (T : Terms A s (1/4)) (h : ℝ) (w : A false W) :=
  T.go (turn T (T.leaf X 0 3) (T.leaf Y 0 3) w) (T.leaf Y 1 h)

def partPath (s h b : ℝ) :=
  Path.node (twoPath s (1/4) 3 3 b) (fwd s) h

def guardRef (T : Terms A s (1/4)) (p : ℝ) :=
  T.back (T.leaf J 1 p) (T.leaf W 0 0)

theorem no_earlier_w (T : Terms A s (1/4)) (h : ℝ) (z : A false W) :
    beforeLast T h (0+z) - (0 : A false J) = beforeLast T h z := by
  rw [zero_add, sub_zero]

/-- Fixed probes are at 1/4 on X and M on J. The two factors in the
last comparison are (x,y,a,z) and (e,w with the reference attached).
The last two identifications name ordinary independent gate chains.
All charges concern actual terms with their original bracketing. -/
structure Trial (T : Terms A s (1/4)) (C : ChainRules (s^3)) (h p M b : ℝ) where
  pair : A false X → A false J → ℝ
  afterDiff : A false X → ℝ
  afterRef : A false J → ℝ
  alone : A false J → ℝ
  costD : ℝ
  tapD : A false J → Prop
  dif : tapD (beforeLast T h (T.leaf W 0 0)-T.leaf J 1 p)
  supplyD : A false X → Prop
  point : ∀ j, tapD j → Pass (bwd s (1/4)) M 0 (1/4) →
    supplyD (T.back j (T.leaf W 0 0))
  plus : ∀ x y, supplyD x → afterDiff (x+y) = afterDiff y
  orderD : ∀ x, pair x (beforeLast T h (T.leaf W 0 0)-T.leaf J 1 p) = costD + afterDiff x
  orderR : ∀ j, pair (guardRef T p) j = T.fee (guardRef T p) (1/4) + afterRef j
  -- §4.5 tap defect, in either order.
  reserve : ∀ x j k, T.tap (i := J) (d := false) j p → T.tap k p → p ≤ M →
    pair x (j-k) ≤ T.fee x (1/4) + (M-p)*(mass 0 (s^3)*log 2)
  cap : ∀ (x : A false X) q, T.tap x q → q ≤ 1/4 →
    T.fee x (1/4) ≤ (1/4-q)*unitK s
  -- Triangular substitution on w, followed by deletion of a supplied summand.
  reindex : T.tap (T.leaf W 2 b) 0 →
    pair (guardRef T p) (beforeLast T h (T.leaf W 0 0)-T.leaf J 1 p) =
    pair (T.back (T.leaf J 1 p) (T.leaf W 0 0+T.leaf W 2 b))
      (beforeLast T h (T.leaf W 0 0+T.leaf W 2 b)-T.leaf J 1 p)
  drop : ∀ x y j, T.tap y (1/4) → pair (x+y) j = pair x j
  -- 6.24 on the difference after the reference, setting both w and e to zero.
  zero : alone (beforeLast T h (0+T.leaf W 2 b) - (0 : A false J)) ≤
    afterRef (beforeLast T h (T.leaf W 0 0+T.leaf W 2 b)-T.leaf J 1 p)
  identifyRef : T.fee (guardRef T p) (1/4) = C.cost (single (bwd s (1/4)) p 0) (1/4)
  identifyInner : alone (beforeLast T h (T.leaf W 2 b)) = C.cost (partPath s h b) M

theorem last_exchange (E : Trial T C h p M b)
    (hx : Pass (bwd s (1/4)) M 0 (1/4)) :
    E.pair (guardRef T p) (beforeLast T h (T.leaf W 0 0)-T.leaf J 1 p) =
    E.pair (diagonal T h) (beforeLast T h (T.leaf W 0 0)-T.leaf J 1 p) := by
  have hr := E.plus _ (guardRef T p) (E.point _ E.dif hx)
  unfold guardRef at hr
  rw [map_sub,AddMonoidHom.sub_apply,sub_add_cancel] at hr
  rw [E.orderD,E.orderD]
  exact congrArg (E.costD + ·) hr.symm

theorem last_guard (E : Trial T C h p M b)
    (hb : 0 ≤ b) (hy : Pass (bwd s (1/4)) p b (1/4)) :
    C.cost (single (bwd s (1/4)) p 0) (1/4) + C.cost (partPath s h b) M ≤
    E.pair (guardRef T p) (beforeLast T h (T.leaf W 0 0)-T.leaf J 1 p) := by
  have h₁ := T.at_leaf J 1 p
  have h₂ := T.at_leaf W 2 b
  have h₃ := T.up h₁ h₂ hy
  have h₄ := E.zero
  rw [no_earlier_w,E.identifyInner] at h₄
  rw [E.reindex (T.lower h₂ hb),map_add,E.drop _ _ _ h₃]
  change _ ≤ E.pair (guardRef T p) _
  rw [E.orderR,E.identifyRef]
  exact add_le_add_right h₄ _

theorem single_exchange (E : Trial T C h p M b) (hs : Narrow s)
    (hp : T.tap (beforeLast T h (T.leaf W 0 0)) p) (hm : p ≤ M) (hb : 0 ≤ b)
    (hx : Pass (bwd s (1/4)) M 0 (1/4)) (hy : Pass (bwd s (1/4)) p b (1/4)) :
    C.cost (single (bwd s (1/4)) p 0) (1/4) + C.cost (partPath s h b) M ≤
      debt T h + s^3*(M-p)*log 2 := by
  have hh := last_guard E hb hy
  rw [last_exchange E hx] at hh
  have ht := hh.trans (E.reserve _ _ _ hp (T.at_leaf J 1 p) hm)
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass_bounds (c := 0) (pow_pos hs.1 3)).2 (sub_nonneg.mpr hm))
    (show 0 ≤ log 2 by linarith [log2_range.1])
  unfold debt
  linarith only [ht,hk]

end
end Rise
