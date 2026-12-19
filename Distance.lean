import PortDistance
import CountableEntropy

/-!
Unified entry point. Outside the feasibility region even a sequence of
monotone bills cannot approach the two prescribed errors. The height 5/4
also gives a concrete strictly partial bridge at every allowed width.
-/
namespace Rise
noncomputable section
open Tap

def edgeDrop (a p d Δ : ℝ) : ℝ := max (Δ-a) (max (Δ-d) (d-p))

theorem monotone_edge {F G : Bill} (hm : Monotone G) (S : Finset Tap) (q : Tap) (hq : q ∉ S) :
    F S - F (insert q S) ≤ marginalError F G := by
  have h := (abs_le.mp ((marginal_le (F := F) (G := G)).mp le_rfl S q hq)).2
  unfold fee at h
  linarith only [h, hm (Finset.subset_insert q S)]

/-- A quantitative obstruction independent of the competing monotone model. -/
theorem outside_gap {a p d Δ : ℝ} (hΔ : 0 ≤ Δ) (hout : ¬ feasibleBill a p d Δ) :
    Δ/2 < edgeDrop a p d Δ ∧ ∀ G : Bill, Monotone G →
      edgeDrop a p d Δ / 2 ≤ totalError (partialBill a p d Δ) G ∧
      edgeDrop a p d Δ ≤ marginalError (partialBill a p d Δ) G := by
  constructor
  · by_contra! h
    rw [edgeDrop,max_le_iff,max_le_iff] at h
    obtain ⟨ha,hd,hp⟩ := h
    exact hout ⟨hΔ,le_min (by linarith) (by linarith),by linarith⟩
  · intro G hm
    have he : edgeDrop a p d Δ ≤ marginalError (partialBill a p d Δ) G := by
      have step := monotone_edge (F := partialBill a p d Δ) hm
      have ha := step {held} extra (by simp)
      have hd := step {extra} held (by simp)
      have hp := step {held} target (by simp)
      simp [partialBill] at ha hd hp
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    exact ⟨by linarith only [he,marginal_le_twice (partialBill a p d Δ) G],he⟩

/-- Feasibility is necessary even if an arbitrarily small extra error is allowed. -/
theorem approaching_iff {a p d Δ : ℝ} {C : Bill → Prop} (hΔ : 0 ≤ Δ) (hc : ClassicalClass C) :
    (feasibleBill a p d Δ ↔ ∀ ε : ℝ, 0 < ε → ∃ G, C G ∧
      totalError (partialBill a p d Δ) G < Δ/4 + ε) ∧
    (feasibleBill a p d Δ ↔ ∀ ε : ℝ, 0 < ε → ∃ G, C G ∧
      marginalError (partialBill a p d Δ) G < Δ/2 + ε) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hf ε hε
    exact ⟨_,hc.contains _ (best_common hf), (best_errors hf).1.trans_lt (lt_add_of_pos_right _ hε)⟩
  · intro h
    by_contra ho
    obtain ⟨he,hb⟩ := outside_gap hΔ ho
    obtain ⟨G,hG,hu⟩ := h (edgeDrop a p d Δ / 2 - Δ/4) (by linarith)
    linarith only [hu,(hb G (hc.poly G hG).2.1).1]
  · intro hf ε hε
    exact ⟨_,hc.contains _ (best_common hf),
      (best_errors hf).2.1.trans_lt (lt_add_of_pos_right _ hε)⟩
  · intro h
    by_contra ho
    obtain ⟨he,hb⟩ := outside_gap hΔ ho
    obtain ⟨G,hG,hu⟩ := h (edgeDrop a p d Δ - Δ/2) (by linarith)
    linarith only [hu,(hb G (hc.poly G hG).2.1).2]

variable {s : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)} {P : Type} [Lattice P] {B : Fold P (unitK s)}

def fiveQuarters : Level := ⟨5/4,by norm_num⟩

theorem partial_at_five_quarters (D : Angular T) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) :
    let F := physicalBill T W winH fiveQuarters
    let δ := debt T (5/8) - debt T (5/4)
    0 < δ ∧ δ < debt T (5/8) ∧ 0 < debt T (5/4) ∧
    DistanceResult F δ ∧ ExactMinima CountableEntropy F δ := by
  have hz : winH < fiveQuarters := by change (5:ℝ)/8 < 5/4; norm_num
  obtain ⟨hl,hu,_,hr⟩ := partial_bridge_distance D hs W hz (critical_bounds hs).1
  exact ⟨hl,hu,debt_positive D hs (by norm_num) (critical_bounds hs).1,hr,countable_minima hr⟩

end
end Rise
