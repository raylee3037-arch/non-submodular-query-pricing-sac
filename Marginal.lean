import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Three fixed readings. In Q these are Z, A, P. In AC3 they are A₂, J, x̄_A@H.
The background is common to all sets and does not change between quotes.
-/
namespace Rise
noncomputable section

inductive Tap where
  | held | extra | target
  deriving DecidableEq

open Tap
abbrev Bill := Finset Tap → ℝ
def small : Finset Tap := {held}
def large : Finset Tap := {extra, held}
def fee (F : Bill) (S : Finset Tap) (q : Tap) := F (insert q S) - F S
def Submodular (F : Bill) : Prop :=
  ∀ S T, F (S ∩ T) + F (S ∪ T) ≤ F S + F T

theorem fresh : small ⊂ large ∧ extra ∉ small ∧ target ∉ small ∧ target ∉ large := by
  decide

/-- A pair always refers to the *same* query. -/
structure Quote where
  early : ℝ
  late : ℝ

def quote (F : Bill) : Quote := ⟨fee F small target, fee F large target⟩
def Falls (q : Quote) : Prop := q.late ≤ q.early
def slack (F : Bill) : ℝ :=
  F large + F (insert target small) - F small - F (insert target large)

theorem slack_eq (F : Bill) : slack F = (quote F).early - (quote F).late := by
  unfold slack quote fee
  dsimp
  ring

theorem submodular_falls {F : Bill} (h : Submodular F) : Falls (quote F) := by
  have h' := h large (insert target small)
  rw [show large ∩ insert target small = small by decide,
      show large ∪ insert target small = insert target large by decide] at h'
  change F (insert target large) - F large ≤ F (insert target small) - F small
  linarith

/-- One nonnegative weight per constituent and the same fixed query charge on both sides. -/
def mix {ι : Type*} (I : Finset ι) (w : ι → ℝ) (q : ι → Quote) (fixed : ℝ) : Quote :=
  ⟨fixed + ∑ i ∈ I, w i * (q i).early, fixed + ∑ i ∈ I, w i * (q i).late⟩

theorem mix_falls {ι : Type*} (I : Finset ι) (w : ι → ℝ) (q : ι → Quote) (fixed : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hq : ∀ i ∈ I, Falls (q i)) :
    Falls (mix I w q fixed) :=
  add_le_add_right (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hq i hi) (hw i hi)) fixed

/-- Persistent supply concerns every extension containing the supplier. -/
def Supplies (F : Bill) (x y : Tap) : Prop :=
  ∀ S : Finset Tap, x ∈ S → F (insert y S) = F S

/-- Two separately priced inputs are additive together. Each alone supplies the old reading.
No increment for the target in either history is a premise. -/
structure Inputs (F : Bill) (a p d : ℝ) : Prop where
  old : F {held} = d
  left : F {extra} = a
  right : F {target} = p
  independent : F {extra, target} = a + p
  byLeft : Supplies F extra held
  byRight : Supplies F target held

variable {F : Bill} {a p d : ℝ}

theorem two_orders (h : Inputs F a p d) :
    quote F = ⟨p - d, p⟩ ∧ fee F small extra = a - d ∧
    fee F (insert target small) extra = a ∧
    F (insert target large) = a + p := by
  have hl : F large = a := by
    rw [show large = insert held {extra} by decide, h.byLeft _ (by simp), h.left]
  have hr : F (insert target small) = p := by
    rw [show insert target small = insert held {target} by decide, h.byRight _ (by simp), h.right]
  have ht : F (insert target large) = a + p := by
    rw [show insert target large = insert held {extra, target} by decide,
        h.byLeft _ (by simp), h.independent]
  have ho : F small = d := h.old
  have hsame : insert extra (insert target small) = insert target large := by decide
  change (Quote.mk (F (insert target small) - F small)
      (F (insert target large) - F large) = _) ∧ F large - F small = _ ∧
      F (insert extra (insert target small)) - F (insert target small) = _ ∧ _
  rw [hsame, ht, hr, ho, hl, add_sub_cancel_left, add_sub_cancel_right]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem obstruction (h : Inputs F a p d) (hd : 0 < d) :
    (quote F).late - (quote F).early = d ∧
    (quote F).early < (quote F).late ∧ slack F = -d ∧ ¬ Submodular F ∧
    ∀ q : Quote, Falls q → q ≠ quote F := by
  have step := (two_orders h).1
  have strict : (quote F).early < (quote F).late := by
    rw [step]
    exact sub_lt_self _ hd
  refine ⟨?_, strict, ?_, fun hF => (not_le.mpr strict) (submodular_falls hF), ?_⟩
  · rw [step]
    exact sub_sub_cancel _ _
  · rw [slack_eq, step]
    dsimp
    ring
  · rintro q hq rfl
    exact (not_le.mpr strict) hq

/-- Even an approximate decreasing fit must miss at least one marginal by half the jump. -/
theorem uniform_error (h : Inputs F a p d) (q : Quote) (hq : Falls q) :
    d / 2 ≤ max |q.early - (quote F).early| |q.late - (quote F).late| := by
  rw [(two_orders h).1]
  dsimp
  unfold Falls at hq
  have h₁ := (le_abs_self (q.early - (p - d))).trans
    (le_max_left _ |q.late - p|)
  have h₂ := (neg_le_abs (q.late - p)).trans (le_max_right |q.early - (p - d)| _)
  linarith

/-- A concrete non-submodular tariff, valid on all eight subsets. The empty and held-only
cases are the only ones where neither supplier is present. -/
def tariff (a p d : ℝ) (S : Finset Tap) : ℝ :=
  if extra ∈ S then (if target ∈ S then a + p else a)
  else if target ∈ S then p else if held ∈ S then d else 0

theorem tariff_inputs (a p d : ℝ) : Inputs (tariff a p d) a p d := by
  refine ⟨by simp [tariff], by simp [tariff], by simp [tariff], by simp [tariff], ?_, ?_⟩
  · intro S hs
    simp [tariff, hs]
  · intro S hs
    simp [tariff, hs]

theorem tariff_mono (hd : 0 ≤ d) (ha : d ≤ a) (hp : d ≤ p) :
    Monotone (tariff a p d) := by
  intro S T h
  have e : extra ∈ S → extra ∈ T := fun hs => h hs
  have t : target ∈ S → target ∈ T := fun hs => h hs
  have o : held ∈ S → held ∈ T := fun hs => h hs
  unfold tariff
  split_ifs <;> first | solve | linarith | solve | tauto

end
end Rise
