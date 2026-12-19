import Experiments

/-!
Per-gate form of the two conditional theorems. A comparison uses one and the
same joint cost in both insertion orders. The bounds on that cost, the first
independent gate, the copy comparison, and the supply premises are the places
where the original SAC results enter. All intermediate prices are arbitrary.
-/
namespace Rise
noncomputable section
open Real Tap

/-- In B4 the difference reading has a capacity upper bound. In the other
order decoupling retains the previous chain and the independent reference. -/
def SwapBound (previous current reference capacity : ℝ) : Prop :=
  ∃ joint : ℝ, reference + previous ≤ joint ∧ joint ≤ current + capacity

theorem swap_step {x y b c : ℝ} (h : SwapBound x y b c) : b - (c - x) ≤ y := by
  obtain ⟨_, hlo, hhi⟩ := h
  linarith only [hlo, hhi]

def diffHeight (β : ℝ) := qHeight β / backMin (1/16) β

theorem Q_from_gates {F : Bill} {β K z c₁ : ℝ} (hβ : β = 1/4 ∨ β = 19/64)
    (hk : 0 < K) (hcap : K ≤ (1/16)^3 * log 2)
    (prices : Inputs F (K/4) (3*K) z)
    (first : (1/16)^3 * diffHeight β * outward (1/16) ≤ c₁)
    (second : SwapBound c₁ z
      ((1/16)^3 * qHeight β * returning (1/16) β)
      ((1/16)^3 * diffHeight β * log 2)) :
    Result F (K/4) (3*K) z (0.0253*K) := by
  apply Q hβ hk hcap prices
  have hs := swap_step second
  unfold qRef
  unfold diffHeight at hs first
  linarith only [first, hs]

/-- Independent chain in Z2–Z3 at n = 2. cᵢ are actual, unnormalised costs.
The copy comparison is applied only after paying the three difference readings. -/
theorem AC3_from_gates {F : Bill} {K δ₂ c₁ c₂ c₃ c₄ : ℝ}
    (hk : 0 < K) (hcap : K ≤ (1/128)^3 * log 2)
    (prices : Inputs F (bridge K) (raisePrice K) δ₂)
    (first : (1/128)^3 * (want₁ - 3) * outward (1/128) ≤ c₁)
    (second : SwapBound c₁ c₂
      ((1/128)^3 * (want₂ - peak₂) * returning (1/128) (1/4))
      ((1/128)^3 * (want₁ - 3) * log 2))
    (third : SwapBound c₂ c₃
      ((1/128)^3 * (want₃ - peak₃) * outward (1/128))
      ((1/128)^3 * (want₂ - cap₂) * log 2))
    (fourth : SwapBound c₃ c₄
      ((1/128)^3 * (1/4 - peak₄) * returning (1/128) (1/4))
      ((1/128)^3 * (want₃ - cap₃) * log 2))
    (copies : c₄ ≤ 2 * δ₂) :
    Result F (19*K/8) (raisePrice K) δ₂ (0.033117*K) := by
  apply AC3 hk hcap prices
  unfold acRef chain
  linarith only [first, swap_step second, swap_step third, swap_step fourth, copies]

/-- Once the empty bill is normalised, the supplied-item rule and the three
unconditional supplier prices force the whole eight-entry table. -/
theorem unique_table {F : Bill} {a p d : ℝ} (h0 : F ∅ = 0) (h : Inputs F a p d) :
    F = tariff a p d := by
  have onlySuppliers (S : Finset Tap) (hS : held ∉ S) : F S = tariff a p d S := by
    by_cases he : extra ∈ S
    · by_cases ht : target ∈ S
      · have e : S = {extra, target} := by ext x; cases x <;> simp [hS, he, ht]
        rw [e, h.independent]
        simp [tariff]
      · have e : S = {extra} := by ext x; cases x <;> simp [hS, he, ht]
        rw [e, h.left]
        simp [tariff]
    · by_cases ht : target ∈ S
      · have e : S = {target} := by ext x; cases x <;> simp [hS, he, ht]
        rw [e, h.right]
        simp [tariff]
      · have e : S = ∅ := by ext x; cases x <;> simp [hS, he, ht]
        rw [e, h0]
        simp [tariff]
  funext S
  by_cases hs : held ∈ S
  · have eq := onlySuppliers (S.erase held) (Finset.notMem_erase _ _)
    have ht := tariff_inputs a p d
    by_cases he : extra ∈ S
    · have hm : extra ∈ S.erase held := by simp [he]
      have eqF := h.byLeft _ hm
      have eqT := ht.byLeft _ hm
      rw [Finset.insert_erase hs] at eqF eqT
      exact eqF.trans (eq.trans eqT.symm)
    by_cases hq : target ∈ S
    · have hm : target ∈ S.erase held := by simp [hq]
      have eqF := h.byRight _ hm
      have eqT := ht.byRight _ hm
      rw [Finset.insert_erase hs] at eqF eqT
      exact eqF.trans (eq.trans eqT.symm)
    have e : S = {held} := by ext x; cases x <;> simp [hs, he, hq]
    rw [e, h.old, ht.old]
  · exact onlySuppliers S hs

end
end Rise
