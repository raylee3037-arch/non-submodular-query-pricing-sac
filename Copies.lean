import Return

/-! Independent copies and a whole-list decoupling. No independence is
asserted between the two occurrences of w in the original circuit. -/
namespace Rise
noncomputable section
open Slot
variable {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {s β : ℝ} (T : Terms A s β)

structure Block (A : Family) where
  x : A false X
  y : A false Y
  a : A false Y
  w : A false W

structure Floors where
  x : ℝ
  y : ℝ
  a : ℝ
  w : ℝ

def blockAt (f : Floors) (n : ℕ) : Block A :=
  ⟨T.leaf X n f.x, T.leaf Y (2*n) f.y, T.leaf Y (2*n+1) f.a, T.leaf W n f.w⟩

def shiftedBlock (p q : Block A) : Block A :=
  ⟨p.x+q.x, p.y+q.y, p.a+q.a, p.w+q.w⟩

def control (f : Floors) (b : ℝ) : Block A :=
  let p := blockAt T f 0
  ⟨p.x, p.y, p.a, p.w + T.leaf W 2 b⟩

def Ready (p : Block A) (f : Floors) :=
  T.tap p.x f.x ∧ T.tap p.y f.y ∧ T.tap p.a f.a ∧ T.tap p.w f.w

theorem control_ready (f : Floors) {b : ℝ} (h : f.w ≤ b) : Ready T (control T f b) f :=
  ⟨T.at_leaf _ _ _, T.at_leaf _ _ _, T.at_leaf _ _ _,
    T.add (T.at_leaf _ _ _) (T.lower (T.at_leaf _ _ _) h)⟩

/-- Only actual binary gate circuits are allowed in the block substitution. -/
inductive Expr : Slot → Type
  | x : Expr X
  | y : Expr Y
  | a : Expr Y
  | w : Expr W
  | go : Expr X → Expr Y → Expr J
  | back : Expr J → Expr W → Expr X

def interpret (p : Block A) : {i : Slot} → Expr i → A false i
  | _, .x => p.x
  | _, .y => p.y
  | _, .a => p.a
  | _, .w => p.w
  | _, .go lhs rhs => T.go (interpret p lhs) (interpret p rhs)
  | _, .back lhs rhs => T.back (interpret p lhs) (interpret p rhs)

def twiceExpr : Expr X := .back (.go (.back (.go .x .y) .w) .a) .w

/-- Names for the very same independent paths in the two presentations. -/
def twoPath (s β a b c : ℝ) :=
  Path.node (single (fwd s) a b) (bwd s β) c
def fourPath (s β a b c d e : ℝ) :=
  Path.node (.node (twoPath s β a b c) (fwd s) d) (bwd s β) e

/-- Generic instances of product additivity, a change of variables on
block 1, and zeroing that whole block. The last two equalities specify
which price the abstract chain notation denotes on independent leaves. -/
structure Products (C : ChainRules (s^3)) : Prop where
  product : ∀ f (E : Expr X) t,
    T.both (interpret T (blockAt T f 0) E) (interpret T (blockAt T f 1) E) t =
      T.fee (interpret T (blockAt T f 0) E) t + T.fee (interpret T (blockAt T f 0) E) t
  reindex : ∀ f (E : Expr X) t b, Ready T (control T f b) f →
    T.both (interpret T (blockAt T f 0) E) (interpret T (blockAt T f 1) E) t =
    T.both (interpret T (blockAt T f 0) E)
      (interpret T (shiftedBlock (blockAt T f 1) (control T f b)) E) t
  zeroBlock : ∀ f (E : Expr X) t b,
    T.both (interpret T (blockAt T f 0) E) (interpret T (control T f b) E) t ≤
    T.both (interpret T (blockAt T f 0) E)
      (interpret T (shiftedBlock (blockAt T f 1) (control T f b)) E) t
  -- Zero only the independent low digit of X, leaving X's other digit and Y,W.
  zeroDigit : ∀ u a b c d e t,
    T.fee (turn T (T.dbl X (T.leaf X 1 a)) (digit T Y b c) (digit T W d e)) t ≤
    T.fee (turn T (digit T X u a) (digit T Y b c) (digit T W d e)) t
  pathTwo : ∀ a b c t,
    T.fee (turn T (T.leaf X 1 a) (T.leaf Y 0 b) (T.leaf W 0 c)) t =
    C.cost (twoPath s β a b c) t
  pathFour : ∀ a b c d e t,
    T.fee (turn T (turn T (T.leaf X 0 a) (T.leaf Y 0 b) (T.leaf W 2 c))
      (T.leaf Y 1 d) (T.leaf W 0 e)) t = C.cost (fourPath s β a b c d e) t

theorem q_isolate {β : ℝ} (T : Terms A (1/16) β) {C : ChainRules ((1/16)^3)}
    (P : Products T C) :
    C.cost (qPath β) (qHeight β) ≤ T.fee (firstReturn T 0 0) (qHeight β) := by
  have h := P.zeroDigit 3 0 0 0 0 0 (qHeight β)
  unfold turn at h
  rw [T.high_left, T.high_return, T.inject, red_digit, red_digit] at h
  rw [← show twoPath (1/16) β 0 0 0 = qPath β from rfl, ← P.pathTwo]
  exact h

/-- Z3 at degree two, expanded before doing any price comparisons. -/
theorem difference_expand (x y a w b) :
    repeated T x y a (w+b) - repeated T x y a w =
    turn T (turn T x y (w+b)) a b + turn T (turn T x y b) a w := by
  simp only [repeated, turn, map_add, AddMonoidHom.add_apply]
  abel

theorem aux_free (T : Terms A (1/128) (1/4))
    {x y a w b} (hx : T.tap (i := X) (d := false) x 3)
    (hy : T.tap (i := Y) (d := false) y 3) (ha : T.tap (i := Y) (d := false) a (5/8))
    (hw : T.tap (i := W) (d := false) w 0) (hb : T.tap (i := W) (d := false) b side) :
    T.tap (turn T (turn T x y (w+b)) a b) (1/4) := by
  have hs : 0 ≤ side ∧ side ≤ 6873/10000 := by
    norm_num [side,g,u,v,vHigh,backMin,leftMin]
  have hi := turn_supply T hx hy (T.add hw (T.lower hb hs.1))
    (pass_left (c := 3) le_rfl (by simp))
    (pass_left (c := 3*v) (by norm_num) (by norm_num [bwd,v,backMin]))
  exact turn_supply T hi ha hb
    (pass_left (c := 6873/10000) (by norm_num [v,backMin]) (by norm_num [fwd,v,backMin]))
    (pass_left hs.2 (by norm_num [bwd,side,g,u,v,vHigh,backMin,leftMin]))

theorem ac_copies (T : Terms A (1/128) (1/4)) {C : ChainRules ((1/128)^3)}
    (P : Products T C) :
    C.cost path₄ (1/4) ≤ 2 * T.fee (secondReturn T 3 (5/8)) (1/4) := by
  let f : Floors := ⟨3,3,5/8,0⟩
  let x := T.leaf X 0 3
  let y := T.leaf Y 0 3
  let a := T.leaf Y 1 (5/8)
  let w := T.leaf W 0 0
  let b := T.leaf W 2 side
  have hready := control_ready T f (b := side) (by
    change 0 ≤ side
    norm_num [side,g,u,v,vHigh,backMin,leftMin])
  have hc : T.both (repeated T x y a w) (repeated T x y a (w+b)) (1/4) ≤
      T.fee (repeated T x y a w) (1/4) + T.fee (repeated T x y a w) (1/4) := by
    have cmp := P.zeroBlock f twiceExpr (1/4) side
    rw [← P.reindex f twiceExpr (1/4) side hready, P.product] at cmp
    exact cmp
  have hd := (T.subtract _ _ _).trans hc
  have hh : T.tap (turn T (turn T x y (w+b)) a b) (1/4) :=
    aux_free T (T.at_leaf _ _ _) (T.at_leaf _ _ _) (T.at_leaf _ _ _)
      (T.at_leaf _ _ _) (T.at_leaf _ _ _)
  rw [difference_expand, T.remove hh] at hd
  rw [ac_reduce T (by norm_num) (by norm_num), two_mul]
  exact (P.pathFour 3 3 side (5/8) 0 (1/4)).symm.trans_le hd

end
end Rise
