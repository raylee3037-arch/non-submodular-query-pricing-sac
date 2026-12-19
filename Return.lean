import Chains

/-!
SAC §6.3 term groups. X → J → X is always parenthesized in that order.
false = F₂, true = Z/4. A variable is indexed by its sector, name and
initial height. Every calculation uses only finitely many independent leaves.
-/
namespace Rise
noncomputable section
inductive Slot | X | Y | W | J
open Slot
abbrev Family := Bool → Slot → Type

variable {A : Family} [∀ n i, AddCommGroup (A n i)]

/-- Interfaces for term-group operations and ordinary tap consequences.
Only the additive embedding of the high bit is a homomorphism. -/
structure Terms (A : Family) [∀ n i, AddCommGroup (A n i)] (s β : ℝ) where
  leaf : ∀ i, ℕ → ℝ → A false i
  lift : ∀ i, ℕ → ℝ → A true i
  red : ∀ i, A true i →+ A false i
  dbl : ∀ i, A false i →+ A true i
  red_lift : ∀ i n h, red i (lift i n h) = leaf i n h
  red_dbl : ∀ i u, red i (dbl i u) = 0
  go : ∀ {d}, A d X →+ A d Y →+ A d J
  back : ∀ {d}, A d J →+ A d W →+ A d X
  red_go : ∀ x y, red J (go x y) = go (red X x) (red Y y)
  red_back : ∀ j w, red X (back j w) = back (red J j) (red W w)
  high_left : ∀ x y, go (dbl X x) y = dbl J (go x (red Y y))
  high_right : ∀ x y, go x (dbl Y y) = dbl J (go (red X x) y)
  high_return : ∀ j w, back (dbl J j) w = dbl X (back j (red W w))
  tap : ∀ {d i}, A d i → ℝ → Prop
  at_leaf : ∀ i n h, tap (leaf i n h) h
  at_lift : ∀ i n h, tap (lift i n h) h
  at_dbl : ∀ {i} {x : A false i} {h}, tap x h → tap (dbl i x) h
  lower : ∀ {d i} {x : A d i} {a b}, tap x a → b ≤ a → tap x b
  add : ∀ {d i} {x y : A d i} {a}, tap x a → tap y a → tap (x+y) a
  down : ∀ {d} {x : A d X} {y : A d Y} {a b c}, tap x a → tap y b →
    Pass (fwd s) a b c → tap (go x y) c
  up : ∀ {d} {j : A d J} {w : A d W} {a b c}, tap j a → tap w b →
    Pass (bwd s β) a b c → tap (back j w) c
  fee : ∀ {d}, A d X → ℝ → ℝ
  both : A false X → A false X → ℝ → ℝ
  free : ∀ {d} {x : A d X} {t}, tap x t → fee x t = 0
  remove : ∀ {d} {x : A d X} {t}, tap x t → ∀ y, fee (x+y) t = fee y t
  inject : ∀ x t, fee (dbl X x) t = fee x t
  subtract : ∀ x y t, fee (y-x) t ≤ both x y t

variable {s β : ℝ} (T : Terms A s β)

def turn {d} (x : A d X) (y : A d Y) (w : A d W) :=
  T.back (T.go x y) w

def digit (i : Slot) (a b : ℝ) := T.lift i 0 a + T.dbl i (T.leaf i 1 b)

theorem red_digit (i : Slot) (a b : ℝ) :
    T.red i (digit T i a b) = T.leaf i 0 a := by
  simp [digit, T.red_lift, T.red_dbl]

theorem red_turn (x y w) :
    T.red X (turn T x y w) = turn T (T.red X x) (T.red Y y) (T.red W w) := by
  simp [turn, T.red_back, T.red_go]

theorem split_left (x : A true X) (a : A false X) (y w) :
    turn T (x + T.dbl X a) y w =
      turn T x y w + T.dbl X (turn T a (T.red Y y) (T.red W w)) := by
  simp [turn, map_add, T.high_left, T.high_return]

theorem split_right (x : A true X) (y : A true Y) (a : A false Y) (w) :
    turn T x (y + T.dbl Y a) w =
      turn T x y w + T.dbl X (turn T (T.red X x) a (T.red W w)) := by
  simp [turn, map_add, T.high_right, T.high_return]

theorem turn_supply {d} {x : A d X} {y : A d Y} {w : A d W} {a b c u t : ℝ}
    (hx : T.tap x a) (hy : T.tap y b) (hw : T.tap w c)
    (h₁ : Pass (fwd s) a b u) (h₂ : Pass (bwd s β) u c t) :
    T.tap (turn T x y w) t :=
  T.up (T.down hx hy h₁) hw h₂

theorem digit_base {i} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    T.tap (digit T i a b) 0 :=
  T.add (T.lower (T.at_lift _ _ _) ha) (T.at_dbl (T.lower (T.at_leaf _ _ _) hb))

def firstReturn (a b : ℝ) :=
  turn T (digit T X 3 a) (digit T Y b 0) (digit T W 0 0)

def repeated (x y a w) := turn T (turn T (d := false) x y w) a w

def secondReturn (a b : ℝ) :=
  turn T (turn T (digit T X a (1/4)) (digit T Y 3 b) (digit T W 0 0))
    (digit T Y 3 b) (digit T W 0 0)

theorem q_free (hβ : β = 1/4 ∨ β = 19/64) (T : Terms A (1/16) β)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1/4 ≤ a ∨ 1/4 ≤ b) :
    T.fee (firstReturn T a b) (qHeight β) = 0 := by
  apply T.free
  unfold firstReturn
  rw [digit, split_left, red_digit, red_digit]
  have hpass : Pass (bwd (1/16) β) ((1/4) * leftMin (1/16)) 0 (qHeight β) := by
    apply pass_left (by norm_num [leftMin])
    rcases hβ with rfl | rfl <;> norm_num [qHeight, leftMin, backMin, bwd]
  apply T.add
  · exact turn_supply T (T.at_lift _ _ _) (digit_base T hb le_rfl)
      (digit_base T le_rfl le_rfl) (pass_left (by norm_num) (by norm_num [fwd,leftMin])) hpass
  · apply T.at_dbl
    rcases hh with h | h
    · exact turn_supply T (T.lower (T.at_leaf _ _ _) h)
        (T.lower (T.at_leaf _ _ _) hb) (T.at_leaf _ _ _)
        (pass_left (by norm_num) (by norm_num [fwd, leftMin])) hpass
    · exact turn_supply T (T.lower (T.at_leaf _ _ _) ha)
        (T.lower (T.at_leaf _ _ _) h) (T.at_leaf _ _ _)
        (pass_right (by norm_num) (by norm_num [fwd, leftMin])) hpass

/-- The only unsupplied summand can come from the second digit at the last Y slot. -/
theorem ac_reduce (T : Terms A (1/128) (1/4)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    T.fee (secondReturn T a b) (1/4) =
    T.fee (repeated T (T.leaf X 0 a) (T.leaf Y 0 3) (T.leaf Y 1 b) (T.leaf W 0 0)) (1/4) := by
  let x := digit T X a (1/4)
  let y := digit T Y 3 b
  let w := digit T W 0 0
  have hw : T.tap w 0 := digit_base T le_rfl le_rfl
  have hf : T.tap (turn T x y w) 0 :=
    turn_supply T (digit_base T ha (by norm_num)) (digit_base T (by norm_num) hb) hw
      (pass_left (c := 0) le_rfl (by simp)) (pass_left le_rfl (by simp))
  have hh : T.tap (turn T (turn T x y w) (T.lift Y 0 3) w) (1/4) :=
    turn_supply T hf (T.at_lift _ _ _) hw
      (pass_right (c := 7/5) (by norm_num) (by norm_num [fwd]))
      (pass_left (by norm_num) (by norm_num [bwd]))
  change T.fee (turn T (turn T x y w) (T.lift Y 0 3 + T.dbl Y (T.leaf Y 1 b)) w) _ = _
  rw [split_right, T.remove hh, T.inject, red_turn]
  simp only [x,y,w,red_digit,repeated]

theorem ac_free (T : Terms A (1/128) (1/4)) {a b : ℝ} (ha : 3 ≤ a) (hb : 0 ≤ b)
    (h : a = liftHeight ∨ b = 21/8) :
    T.fee (secondReturn T a b) (1/4) = 0 := by
  rw [ac_reduce T (by linarith) hb]
  apply T.free
  have hw := T.at_leaf W 0 0
  rcases h with h | h
  · subst a
    have hfirst := turn_supply T (T.at_leaf X 0 liftHeight) (T.at_leaf Y 0 3) hw
      (pass_left (c := 3/v) ha (by norm_num [liftHeight,g,u,v,fwd,leftMin,backMin]))
      (pass_left (c := 3) (by norm_num [v,backMin]) (by norm_num [v,backMin,bwd]))
    exact turn_supply T hfirst (T.lower (T.at_leaf _ _ _) hb) hw
      (pass_left (c := 7/5) (by norm_num) (by norm_num [fwd]))
      (pass_left (by norm_num) (by norm_num [bwd]))
  · subst b
    have hfirst := turn_supply T (T.lower (T.at_leaf X 0 a) ha) (T.at_leaf Y 0 3) hw
      (pass_left (c := 3) le_rfl (by simp)) (pass_left (c := 0) (by norm_num) (by norm_num [bwd]))
    exact turn_supply T hfirst (T.at_leaf _ _ _) hw
      (pass_right (c := 5/4) (by norm_num) (by norm_num [fwd]))
      (pass_left (by norm_num) (by norm_num [bwd]))

end
end Rise
