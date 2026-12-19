import PartialBill
import ClassicalPrices
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi

/-!
One finite experiment for the entire bill. Every tap is an ordinary random
variable on the same space. Costs are joint entropies in natural units.
-/
namespace Rise
noncomputable section
open Finset Real
open scoped Classical

structure FiniteLaw (Ω : Type) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  total : ∑ w, weight w = 1

variable {Ω A B Z : Type} [Fintype Ω] (P : FiniteLaw Ω)

def atomMass (X : Ω → A) (a : A) : ℝ :=
  ∑ w, if X w = a then P.weight w else 0

/-- Expected negative log probability of the observed fibre. -/
def obsH (X : Ω → A) : ℝ :=
  ∑ w, -P.weight w * log (atomMass P X (X w))

def observe (X : Tap → Ω → B) (S : Finset Tap) (w : Ω) (i : ↥S) := X i.val w

def entropyBill (X : Tap → Ω → B) : Bill := fun S => obsH P (observe X S)

def FiniteEntropy (G : Bill) : Prop :=
  ∃ (Ω B : Type) (_ : Fintype Ω) (P : FiniteLaw Ω) (X : Tap → Ω → B),
    Finite B ∧ G = entropyBill P X

theorem mass_nonneg (X : Ω → A) (a : A) : 0 ≤ atomMass P X a := by
  apply sum_nonneg
  intro w _
  exact ite_nonneg (P.nonneg w) le_rfl

theorem mass_refines (X : Ω → A) (Y : Ω → B) (w : Ω)
    (h : ∀ v, X v = X w → Y v = Y w) : atomMass P X (X w) ≤ atomMass P Y (Y w) := by
  apply sum_le_sum
  intro v _
  by_cases hx : X v = X w
  · simp [hx, h v hx]
  · simp only [hx, ↓reduceIte]
    exact ite_nonneg (P.nonneg v) le_rfl

theorem entropy_refines (X : Ω → A) (Y : Ω → B)
    (h : ∀ v w, X v = X w → Y v = Y w) : obsH P Y ≤ obsH P X := by
  apply sum_le_sum
  intro w _
  rcases (P.nonneg w).eq_or_lt with hw|hw
  · simp [← hw]
  have hx : 0 < atomMass P X (X w) := by
    have hl := single_le_sum (f := fun v => if X v = X w then P.weight v else 0)
      (fun v _ => ite_nonneg (P.nonneg v) le_rfl) (mem_univ w)
    exact hw.trans_le (by simpa [atomMass] using hl)
  exact mul_le_mul_of_nonpos_left (log_le_log hx (mass_refines P X Y w (fun v => h v w)))
    (neg_nonpos.mpr hw.le)

theorem entropy_same (X : Ω → A) (Y : Ω → B)
    (h : ∀ v w, X v = X w ↔ Y v = Y w) : obsH P X = obsH P Y :=
  le_antisymm (entropy_refines P Y X fun v w => (h v w).mpr)
    (entropy_refines P X Y fun v w => (h v w).mp)

omit [Fintype Ω] in
theorem observe_eq (X : Tap → Ω → B) (S : Finset Tap) (v w : Ω) :
    observe X S v = observe X S w ↔ ∀ i ∈ S, X i v = X i w := by
  simp [funext_iff, observe, Subtype.forall]

theorem entropy_mono {G : Bill} (h : FiniteEntropy G) : Monotone G := by
  obtain ⟨Ω,B,_,P,X,_,rfl⟩ := h
  intro S T hst
  apply entropy_refines
  intro v w hv
  rw [observe_eq] at hv ⊢
  exact fun i hi => hv i (hst hi)

theorem mass_expect [Fintype A] (X : Ω → A) (f : A → ℝ) :
    ∑ a, atomMass P X a * f a = ∑ w, P.weight w * f (X w) := by
  simp only [atomMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- This is exactly the ordinary sum over the joint alphabet, including zeros. -/
theorem entropy_sum [Fintype A] (X : Ω → A) :
    obsH P X = ∑ a, negMulLog (atomMass P X a) := by
  simpa [obsH, negMulLog_def, neg_mul, mul_neg] using
    (mass_expect P X (fun a => -log (atomMass P X a))).symm

def jointRead (X : Ω → A) (Y : Ω → B) (w : Ω) := (X w, Y w)

theorem chain_sum [Fintype A] [Fintype B] (X : Ω → A) (Y : Ω → B) :
    obsH P (jointRead X Y) - obsH P X =
      ∑ b, ∑ a, term (atomMass P (jointRead X Y) (a,b)) (atomMass P X a) := by
  have he := mass_expect P (jointRead X Y)
    (fun z => log (atomMass P X z.1) - log (atomMass P (jointRead X Y) z))
  rw [Fintype.sum_prod_type, sum_comm] at he
  unfold term
  rw [he]
  unfold obsH
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  change -P.weight w * log (atomMass P (jointRead X Y) (jointRead X Y w)) -
    -P.weight w * log (atomMass P X (X w)) =
    P.weight w * (log (atomMass P X (X w)) - log (atomMass P (jointRead X Y) (jointRead X Y w)))
  ring

theorem mass_coarsen [Fintype A] (X : Ω → A) (r : A → Z) (z : Z) :
    ∑ a, (if r a = z then atomMass P X a else 0) = atomMass P (r ∘ X) z := by
  simpa [atomMass, mul_ite, Function.comp_def] using
    mass_expect P X (fun a => if r a = z then 1 else 0)

theorem joint_coarsen [Fintype A] (X : Ω → A) (Y : Ω → B) (r : A → Z) (z : Z) (b : B) :
    ∑ a, (if r a = z then atomMass P (jointRead X Y) (a,b) else 0) =
      atomMass P (jointRead (r ∘ X) Y) (z,b) := by
  have move (a : A) :
      (if r a = z then atomMass P (jointRead X Y) (a,b) else 0) =
      ∑ w, if X w = a then (if r a = z ∧ Y w = b then P.weight w else 0) else 0 := by
    by_cases h : r a = z <;> simp [atomMass, jointRead, h, ite_and]
  simp only [move]
  rw [sum_comm]
  simp [atomMass, jointRead]

/-- Coarsening the conditioning variable can only raise conditional entropy.
Use the countable column inequality, here on finite alphabets. -/
theorem entropy_condition [Fintype A] [Fintype B] [Fintype Z]
    (X : Ω → A) (Y : Ω → B) (r : A → Z) :
    obsH P (jointRead X Y) - obsH P X ≤
      obsH P (jointRead (r ∘ X) Y) - obsH P (r ∘ X) := by
  rw [chain_sum, chain_sum]
  apply sum_le_sum
  intro b _
  let p (a : A) := atomMass P (jointRead X Y) (a,b)
  let v (a : A) := atomMass P X a
  have hm (a : A) : p a ≤ v a := by
    apply sum_le_sum
    intro w _
    by_cases h : X w = a
    · by_cases hy : Y w = b <;> simp [jointRead, h, hy, P.nonneg w]
    · simp [jointRead, h]
  have step (z : Z) :
      (∑ a, if r a = z then term (p a) (v a) else 0) ≤
       term (atomMass P (jointRead (r ∘ X) Y) (z,b)) (atomMass P (r ∘ X) z) := by
    have h := (column_bound (fun a => if r a = z then p a else 0)
      (fun a => if r a = z then v a else 0)
      (fun a => ite_nonneg (mass_nonneg P _ _) le_rfl)
      (fun a => by split; exact hm a; exact le_rfl)
      Summable.of_finite Summable.of_finite).2
    simp only [tsum_fintype, p, v, joint_coarsen, mass_coarsen] at h
    refine le_trans (le_of_eq ?_) h
    apply sum_congr rfl
    intro a _
    by_cases ha : r a = z <;> simp [ha, p, v, term]
  have h := sum_le_sum (fun z (_ : z ∈ univ) => step z)
  rw [sum_comm] at h
  simpa [p,v] using h

theorem entropy_submodular {G : Bill} (h : FiniteEntropy G) : Submodular G := by
  obtain ⟨Ω,B,_,P,X,hB,rfl⟩ := h
  let _ := Fintype.ofFinite B
  intro S T
  let r : (↥S → B) → (↥(S ∩ T) → B) := fun f i =>
    f ⟨i.val, (mem_inter.mp i.property).1⟩
  have hu : obsH P (jointRead (observe X S) (observe X T)) = entropyBill P X (S ∪ T) := by
    apply entropy_same
    intro v w
    simp only [jointRead, Prod.mk.injEq, observe_eq, mem_union]
    grind
  have ht : obsH P (jointRead (r ∘ observe X S) (observe X T)) = entropyBill P X T := by
    apply entropy_same
    intro v w
    change (observe X (S ∩ T) v, observe X T v) = (observe X (S ∩ T) w, observe X T w) ↔ _
    simp only [Prod.mk.injEq, observe_eq, mem_inter]
    grind
  have hc := entropy_condition P (observe X S) (observe X T) r
  rw [hu,ht] at hc
  change entropyBill P X (S ∪ T) - entropyBill P X S ≤
    entropyBill P X T - entropyBill P X (S ∩ T) at hc
  linarith only [hc]

end
end Rise
