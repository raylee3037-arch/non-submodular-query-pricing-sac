import Reference

/-!
A bill for finite lists of taps on a single old term. The unchanged base
consists of independent, singly tapped leaves. A list is read as a set.
The inequalities in this file do not assume diminishing conditional cost.
-/
namespace Rise
noncomputable section
open Real

def inside (s x : ℝ) := 0 ≤ x ∧ x ≤ spanS s

/-- Taps on one fixed term of local angular length 2s².
The last two fields express pointwise mask order and free supply. -/
structure Ledger (s : ℝ) where
  charge : List Beam → ℝ
  empty : charge [] = 0
  nonneg : ∀ L, 0 ≤ charge L
  mono : ∀ (L M : List Beam), (∀ f ∈ L, f ∈ M) → charge L ≤ charge M
  fed : Beam → Prop
  baseLevel : ℝ
  floor : fed (level baseLevel)
  weaken : ∀ f g : Beam, fed f → (∀ x, inside s x → g x ≤ f x) → fed g
  free : ∀ L, (∀ g ∈ L, fed g) → charge L = 0

variable {s : ℝ} {d : Way} {P O : Ledger s} {r : ℝ}

def StrictAt (P : Ledger s) (p : ℝ) := ∀ a : Beam, p < a 0 → 0 < P.charge [a]

def WithinPatch (D : Patch s) (L : List Beam) (g : Beam) (Δ : ℝ) :=
  (∀ x, inside s x → ∃ f ∈ L, g x - Δ ≤ f x) ∧
  (∀ x, inside s x → ¬band D.x D.k x → ∃ f ∈ L, g x ≤ f x)

/-- Conditioning on the list is represented by the same price function.
Two copies start independent. The second is shifted by the first block
and by a separate narrow right input. Each old leaf is recoverable at its
original tap, including the leaf on the right if g dominates its floor.
Only then is the original second block replaced by zero. -/
structure Paired (P O : Ledger s) (L : List Beam) (t : Beam) (d : Way)
    (D : Patch s) (r : ℝ) (g : Beam) (realCost : ℝ) where
  independent : ℝ
  shifted : ℝ
  narrowed : ℝ
  product : independent = P.charge L + O.charge [t]
  reindex : (∀ y, band (D.y d) D.r y → r ≤ g y) → independent = shifted
  zeroBlock : narrowed ≤ shifted
  restrictOutput : (∀ z, band D.z (D.w d) z → g z ≤ t (edgeC s-z)) →
    P.charge L + realCost ≤ narrowed

/-- Working after L. DTap = (P-X')@g, where the independent X' has type K,
tapped at g-Δ. Actual and reference outputs are read on the same subinterval.
After DTap the gate with the shared narrow right leaf is additive. -/
structure SwapPatch (P : Ledger s) (L : List Beam) (D : Patch s) (d : Way)
    (g : Beam) (Δ realCost refCost : ℝ) where
  afterReal : ℝ
  afterRef : ℝ
  first : ℝ
  I : Type
  R : Type
  [leftGroup : AddCommGroup I]
  [resultGroup : AddCommGroup R]
  old : I
  fresh : I
  gate : I →+ R
  supplied : R → Prop
  tapped : I → Prop
  diff : tapped (old-fresh)
  -- The right leaf has tap g. Gate multiplication at this point and the fragment lemma.
  commonPoint : ∀ x, tapped x → supplied (gate x)
  last : R → ℝ
  addFree : ∀ a b, supplied a → last (a+b) = last b
  orderA : realCost + afterReal = first + last (gate old)
  orderB : refCost + afterRef = first + last (gate fresh)
  -- §5 mask defect on K, §6.24 after the reference output on the separate factor.
  cap : 0 < Δ → WithinPatch D L g Δ → afterReal ≤ Δ * D.a d * log 2
  zeroRef : P.charge (g::L) - P.charge L ≤ afterRef

attribute [instance] SwapPatch.leftGroup SwapPatch.resultGroup

theorem patch_exchange {D : Patch s} {L : List Beam} {g : Beam} {Δ a b : ℝ}
    (E : SwapPatch P L D d g Δ a b) :
    a + E.afterReal = b + E.afterRef := by
  have he := E.addFree _ (E.gate E.fresh) (E.commonPoint _ E.diff)
  rw [map_sub,sub_add_cancel] at he
  rw [E.orderA, E.orderB, he]

/-- One actual gate P × Y → O in a chain. Y is a fresh right leaf at r.
The output point g uses ambient coordinate C-z. The other fields implement
the two standard attachment experiments with a fresh reference on K. -/
structure Link (P O : Ledger s) (d : Way) (r : ℝ) where
  send : ∀ g : Beam, P.fed g →
    (∀ y, inside s y → g (edgeY s d y) ≤ r) → O.fed (g.flip (edgeC s))
  reference : ∀ D : Patch s, PairModel d D
  realCost : List Beam → Patch s → Beam → ℝ
  copies : ∀ L t D g, Paired P O L t d D r g (realCost L D g)
  swap : ∀ L D g Δ, SwapPatch P L D d g Δ (realCost L D g)
    ((reference D).cost (g.lowerBy Δ) g g)

theorem local_increment (E : Link P O d r) (hs : Narrow s) {D : Patch s} {η Δ : ℝ}
    (hf : Fine D η) (hd : 0 < Δ) {L : List Beam} {g : Beam} (t : Beam)
    (hL : WithinPatch D L g Δ)
    (hy : ∀ y, band (D.y d) D.r y → r ≤ g y)
    (hz : ∀ z, band D.z (D.w d) z → g z ≤ t (edgeC s-z)) :
    P.charge (g::L) ≤ P.charge L + (O.charge [t] + 96*η*Δ*(s*D.k)*log 2) := by
  have B := E.copies L t D g
  have hcost := (B.restrictOutput hz).trans B.zeroBlock
  rw [← B.reindex hy, B.product] at hcost
  have S := E.swap L D g Δ
  have h₀ := reference_bound (E.reference D) hs hf g hd
  have h₁ := (mass_ratio d hs hf).2.1
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 96*η*Δ*log 2 from mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hf.pos.le) hd.le) (by linarith [log2_range.1]))
  linarith only [hcost,S.cap hd hL,S.zeroRef,patch_exchange S,h₀,h₂]

end
end Rise
