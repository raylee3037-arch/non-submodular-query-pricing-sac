import Marginal
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
The residual charge after A is d - Δ. We do not require that A supply D.
All three errors are actual finite maxima, not asymptotic estimates.
-/
namespace Rise
noncomputable section
open Tap Finset

instance : Fintype Tap := ⟨{held, extra, target}, by intro t; cases t <;> simp⟩

def partialBill (a p d Δ : ℝ) (S : Finset Tap) : ℝ :=
  (if extra ∈ S then a else 0) + (if target ∈ S then p else 0) +
  (if held ∈ S ∧ target ∉ S then d - (if extra ∈ S then Δ else 0) else 0)

def feasibleBill (a p d Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ Δ ≤ min (2*a) (2*d) ∧ d - Δ/2 ≤ p

def queries : Finset (Finset Tap × Tap) :=
  univ.filter (fun e => e.2 ∉ e.1)

theorem domain_sizes :
    (univ : Finset (Finset Tap)).card = 8 ∧ queries.card = 12 := by decide

theorem queries_nonempty : queries.Nonempty :=
  ⟨(small, target), by simp [queries, small]⟩

def totalError (F G : Bill) : ℝ :=
  univ.sup' univ_nonempty (fun S => |G S - F S|)

def marginalError (F G : Bill) : ℝ :=
  queries.sup' queries_nonempty (fun e => |fee G e.1 e.2 - fee F e.1 e.2|)

def pairError (F : Bill) (q : Quote) : ℝ :=
  max |q.early - (quote F).early| |q.late - (quote F).late|

def threeErrors (F G : Bill) (Δ : ℝ) : Prop :=
  totalError F G = Δ/4 ∧ marginalError F G = Δ/2 ∧ pairError F (quote G) = Δ/2

variable {a p d Δ : ℝ} {F G : Bill}

theorem partial_full (a p d : ℝ) : partialBill a p d d = tariff a p d := by
  funext S
  by_cases ha : extra ∈ S <;> by_cases hp : target ∈ S <;> by_cases hd : held ∈ S <;>
    simp [partialBill, tariff, ha, hp, hd]

theorem partial_quote (a p d Δ : ℝ) :
    quote (partialBill a p d Δ) = ⟨p-d, p-d+Δ⟩ := by
  simp [quote, fee, small, large, partialBill]
  ring

theorem partial_slack (a p d Δ : ℝ) : slack (partialBill a p d Δ) = -Δ := by
  rw [slack_eq, partial_quote]
  dsimp
  ring

theorem total_le {r : ℝ} : totalError F G ≤ r ↔ ∀ S, |G S - F S| ≤ r := by
  simp [totalError, sup'_le_iff]

theorem marginal_le {r : ℝ} : marginalError F G ≤ r ↔
    ∀ S q, q ∉ S → |fee G S q - fee F S q| ≤ r := by
  simp [marginalError, sup'_le_iff, queries]

theorem pair_le_marginal (F G : Bill) : pairError F (quote G) ≤ marginalError F G := by
  have h := (marginal_le (F := F) (G := G)).mp le_rfl
  exact max_le (h _ _ fresh.2.2.1) (h _ _ fresh.2.2.2)

theorem marginal_le_twice (F G : Bill) : marginalError F G ≤ 2 * totalError F G := by
  have h := (total_le (F := F) (G := G)).mp le_rfl
  apply marginal_le.mpr
  intro S q _
  unfold fee
  apply abs_le.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h (insert q S))
  constructor <;> linarith

/-- Requires only that the competing pair decrease, even for a partial bridge. -/
theorem partial_pair_lower (a p d Δ : ℝ) {q : Quote} (hq : Falls q) :
    Δ/2 ≤ pairError (partialBill a p d Δ) q := by
  unfold pairError
  rw [partial_quote]
  dsimp
  unfold Falls at hq
  have h₁ := (le_abs_self (q.early - (p-d))).trans
    (le_max_left _ |q.late - (p-d+Δ)|)
  have h₂ := (neg_le_abs (q.late - (p-d+Δ))).trans
    (le_max_right |q.early - (p-d)| _)
  linarith

theorem partial_lower (a p d Δ : ℝ) (hG : Submodular G) :
    Δ/4 ≤ totalError (partialBill a p d Δ) G ∧
    Δ/2 ≤ marginalError (partialBill a p d Δ) G ∧
    Δ/2 ≤ pairError (partialBill a p d Δ) (quote G) := by
  have h := partial_pair_lower a p d Δ (submodular_falls hG)
  have hm := h.trans (pair_le_marginal _ _)
  exact ⟨by linarith only [hm, marginal_le_twice (partialBill a p d Δ) G], hm, h⟩

theorem partial_exact_of_upper (hG : Submodular G)
    (hu : totalError (partialBill a p d Δ) G ≤ Δ/4) :
    threeErrors (partialBill a p d Δ) G Δ := by
  obtain ⟨ht, hm, hq⟩ := partial_lower a p d Δ hG
  have hm' : marginalError (partialBill a p d Δ) G ≤ Δ/2 := by
    linarith only [hu, marginal_le_twice (partialBill a p d Δ) G]
  exact ⟨le_antisymm hu ht, le_antisymm hm' hm,
    le_antisymm ((pair_le_marginal _ _).trans hm') hq⟩

/-- The three edges D → AD, A → AD and D → PD force all constraints.
Even monotonicity alone is enough for this direction. -/
theorem necessary_marginal (hΔ : 0 ≤ Δ) (hG : Monotone G)
    (he : marginalError (partialBill a p d Δ) G ≤ Δ/2) :
    feasibleBill a p d Δ := by
  have step (S : Finset Tap) (q : Tap) (hq : q ∉ S) :
      -(Δ/2) ≤ fee (partialBill a p d Δ) S q := by
    have h := (abs_le.mp (marginal_le.mp he S q hq)).2
    have hg : 0 ≤ fee G S q := sub_nonneg.mpr (hG (subset_insert q S))
    linarith only [h,hg]
  have ha := step {held} extra (by simp)
  have hd := step {extra} held (by simp)
  have hp := step {held} target (by simp)
  simp [fee, partialBill] at ha hd hp
  exact ⟨hΔ, le_min (by linarith) (by linarith), by linarith⟩

theorem necessary_total (hΔ : 0 ≤ Δ) (hG : Monotone G)
    (he : totalError (partialBill a p d Δ) G ≤ Δ/4) :
    feasibleBill a p d Δ :=
  necessary_marginal hΔ hG (by linarith only [he, marginal_le_twice (partialBill a p d Δ) G])

/-- One shared source is visible exactly when at least one designated tap is read. -/
def covers (T : Finset Tap) (c : ℝ) (S : Finset Tap) : ℝ :=
  if ∃ i ∈ T, i ∈ S then c else 0

def bestBill (a p d Δ : ℝ) : Bill :=
  covers {extra} (a-Δ/2) + covers {target} (p-d+Δ/2) +
    covers {target,held} (d-Δ/2) + covers {extra,target,held} (Δ/4)

theorem best_uniform (hf : feasibleBill a p d Δ) :
    totalError (partialBill a p d Δ) (bestBill a p d Δ) ≤ Δ/4 := by
  have hΔ := hf.1
  apply total_le.mpr
  intro S
  apply abs_le.mpr
  by_cases ha : extra ∈ S <;> by_cases hp : target ∈ S <;> by_cases hd : held ∈ S <;>
    simp [bestBill, covers, partialBill, ha, hp, hd] <;> (try constructor) <;> linarith

end
end Rise
