import Ports
import Copies

/-!
Input data are a relative SAC calculus, its product interpretation and readings
of the physical connections. Neither the 8 prices, supplies, conditional
marginals, mixed-floor lower bounds nor the copy inequality are parameters.
-/
namespace Rise
noncomputable section
open Real Tap Slot

def unitK (s : ℝ) := mass s (s^3) * log 2

theorem unit_bounds {s : ℝ} (hs : 0 < s) :
    0 < unitK s ∧ unitK s ≤ s^3 * log 2 ∧ mass (-s) (s^3) * log 2 = unitK s := by
  have hw := pow_pos hs 3
  have hl : 0 < log 2 := log_pos (by norm_num)
  exact ⟨mul_pos (mass_positive hw) hl,
    mul_le_mul_of_nonneg_right (mass_bounds hw).2 hl.le, by rw [mass_reflect]; rfl⟩

/-- c is the response to the fixed held item after first reading the
independent X and Y digits. oldList is their joint cost by SAC 6.19.
The indicator l controls the independent raise, d the presence of the held item. -/
def oldList (K liftCost : ℝ) (c : Bool → ℝ → ℝ) (l d : Bool) (h : Level) :=
  (h:ℝ)*K + (if l then liftCost else 0) + (if d then c l h else 0)

variable {P : Type} [Lattice P] {K L : ℝ} {B : Fold P K} {c : Bool → ℝ → ℝ}
abbrev Site (B : Fold P K) (L : ℝ) (c : Bool → ℝ → ℝ) :=
  ∀ l d, Readings B (oldList K L c l d)

/-- The four pre-existing windows remain in every bill. The empty observation
is subtracted after including them, never after removing a real port. -/
def deltaCost (W : Site B L c) (h b : Level) (l d j : Bool) :=
  outside (W l d) h b j - outside (W false false) h b false

theorem delta_identity (W : Site B L c) {h b : Level} (hb : h ≤ b) (l d j : Bool) :
    deltaCost W h b l d j =
      (if l then L else 0) + (if j then (3-(h:ℝ))*K else 0) +
        (if d then c l (if j then (b:ℝ) else (h:ℝ)) else 0) := by
  unfold deltaCost
  cases j
  · rw [no_bridge, no_bridge]
    simp only [oldList, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [with_bridge _ hb, no_bridge]
    simp only [oldList, Bool.false_eq_true, ↓reduceIte]
    ring

def qBill (W : Site B L c) (S : Finset Tap) :=
  deltaCost W low high (decide (extra ∈ S)) (decide (held ∈ S)) (decide (target ∈ S))

def acBill (W : Site B L c) (S : Finset Tap) :=
  deltaCost W winH winB (decide (target ∈ S)) (decide (held ∈ S)) (decide (extra ∈ S))

theorem q_table (W : Site B L c) (hx : c true 0 = 0) (hy : ∀ l, c l 3 = 0) :
    qBill W = tariff L (3*K) (c false 0) := by
  funext S
  unfold qBill
  rw [delta_identity W (low_le high)]
  by_cases e : extra ∈ S <;> by_cases p : target ∈ S <;> by_cases z : held ∈ S <;>
    simp [tariff, e,p,z,low,high,hx,hy]

theorem ac_table (W : Site B L c) (hx : c true (5/8) = 0) (hy : ∀ l, c l (21/8) = 0) :
    acBill W = tariff (bridge K) L (c false (5/8)) := by
  have h : winH ≤ winB := by change (5:ℝ)/8 ≤ 21/8; norm_num
  funext S
  unfold acBill
  rw [delta_identity W h, bridge_price]
  by_cases e : extra ∈ S <;> by_cases p : target ∈ S <;> by_cases z : held ∈ S <;>
    simp [tariff,e,p,z,winH,winB,hx,hy] <;> ring

variable {A : Family} [∀ n i, AddCommGroup (A n i)]

def qResponse {β : ℝ} (T : Terms A (1/16) β) (l : Bool) (y : ℝ) :=
  T.fee (firstReturn T (if l then 1/4 else 0) y) (qHeight β)
def acResponse (T : Terms A (1/128) (1/4)) (l : Bool) (y : ℝ) :=
  T.fee (secondReturn T (if l then liftHeight else 3) y) (1/4)

/-- Q from the two-gate calculus and the crossed original ports. -/
theorem Q_SAC {β : ℝ} (hβ : β = 1/4 ∨ β = 19/64)
    (T : Terms A (1/16) β) {C : ChainRules ((1/16)^3)} (pc : Products T C)
    {D : Fold P (unitK (1/16))}
    (W : Site D (unitK (1/16)/4) (qResponse T)) :
    Result (qBill W) (unitK (1/16)/4) (3*unitK (1/16))
      (qResponse T false 0) (0.0253*unitK (1/16)) := by
  have hx : qResponse T true 0 = 0 :=
    q_free hβ T (a := 1/4) (by norm_num) le_rfl (Or.inl le_rfl)
  have hy : ∀ l, qResponse T l 3 = 0 := by
    intro l
    unfold qResponse
    exact q_free hβ T (by cases l <;> norm_num) (by norm_num) (Or.inr (by norm_num))
  have hu := unit_bounds (layoutQ hβ).1
  apply Q hβ hu.1 hu.2.1
  · rw [q_table W hx hy]
    exact tariff_inputs _ _ _
  · exact (q_chain C hβ).trans (q_isolate T pc)

/-- AC3 from the four-gate comparison with the same original W reused. -/
theorem AC3_SAC (T : Terms A (1/128) (1/4)) {C : ChainRules ((1/128)^3)}
    (pc : Products T C) {D : Fold P (unitK (1/128))}
    (W : Site D (raisePrice (unitK (1/128))) (acResponse T)) :
    Result (acBill W) (19*unitK (1/128)/8) (raisePrice (unitK (1/128)))
      (acResponse T false (5/8)) (0.033117*unitK (1/128)) := by
  have hh : 3 ≤ liftHeight := by rw [ac_heights.1]; norm_num
  have hx : acResponse T true (5/8) = 0 :=
    ac_free T hh (by norm_num) (Or.inl rfl)
  have hy : ∀ l, acResponse T l (21/8) = 0 := by
    intro l
    unfold acResponse
    exact ac_free T (by cases l <;> first | exact hh | exact le_rfl) (by norm_num) (Or.inr rfl)
  have hu := unit_bounds layoutAC.1
  apply AC3 hu.1 hu.2.1
  · rw [ac_table W hx hy]
    exact tariff_inputs _ _ _
  · exact (ac_chain C).trans (ac_copies T pc)

end
end Rise
