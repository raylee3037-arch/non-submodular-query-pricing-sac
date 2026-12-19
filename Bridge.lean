import Diagonal
import Contacts

/-!
What is paid by the same query before and after the extra connection.
The two physical port heights may vary. The W1 family is a special case.
-/
namespace Rise
noncomputable section
open Tap Slot

variable {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {s h b : ℝ} {T : Terms A s (1/4)}

def jump (T : Terms A s (1/4)) (h b : ℝ) := debt T h - debt T b

theorem jump_upper (D : Angular T) (hh : 0 ≤ h) (hb : h ≤ b) :
    jump T h b ≤ min (debt T h) ((b-h)*unitK s) := by
  have hm := D.order h b hh hb
  unfold joined at hm
  unfold jump
  exact le_min (sub_le_self _ (debt_nonneg D b)) (by linarith only [hm])

theorem jump_lower (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) (hb : h ≤ b)
    (hp : h < critical s) :
    ((min b (critical s)-h)/(critical s-h))*debt T h ≤ jump T h b := by
  unfold jump
  rcases le_total b (critical s) with hu|hu
  · rw [min_eq_left hu]
    have he : (min b (critical s)-h)/(critical s-h)+(critical s-b)/(critical s-h) = 1 := by
      rw [min_eq_left hu,← add_div, show b-h+(critical s-b) = critical s-h by ring,
        div_self (sub_pos.mpr hp).ne']
    rw [min_eq_left hu] at he
    have h₀ := congrArg (fun x : ℝ => x * debt T h) he
    linarith only [h₀,debt_chord D hs hh hb hu hp]
  · rw [min_eq_right hu, div_self (sub_pos.mpr hp).ne', debt_free D hs hu, sub_zero, one_mul]

theorem jump_iff (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) (hb : h ≤ b) :
    (0 < jump T h b ↔ h < b ∧ h < critical s) ∧
    (jump T h b = 0 ↔ b = h ∨ critical s ≤ h) := by
  rcases hb.eq_or_lt with he|he
  · subst b
    simp [jump]
  rcases lt_or_ge h (critical s) with hu|hu
  · have hp : 0 < jump T h b :=
      lt_of_lt_of_le (mul_pos (div_pos (sub_pos.mpr (lt_min he hu)) (sub_pos.mpr hu))
        (debt_positive D hs hh hu)) (jump_lower D hs hh hb hu)
    exact ⟨iff_of_true hp ⟨he,hu⟩,
      iff_of_false hp.ne' (not_or.mpr ⟨he.ne',not_le.mpr hu⟩)⟩
  · have hz : jump T h b = 0 := by
      rw [jump,debt_free D hs hu,debt_free D hs (hu.trans hb),sub_self]
    exact ⟨iff_of_false (by rw [hz];exact lt_irrefl _) (fun u => (not_lt.mpr hu) u.2),
      iff_of_true hz (Or.inr hu)⟩

def responseAt (T : Terms A s (1/4)) (l : Bool) (y : ℝ) :=
  T.fee (secondReturn T (if l then queryHeight s else 3) y) (1/4)

def bridgeFrame (h b : Level) : Frame :=
  ⟨folded (-10) high, folded (-8) h ⊔ folded (-7) b,
   folded (-9) high, folded (-8) b ⊔ folded (-7) h⟩

theorem frame_identity (h b : Level) : bridgeFrame h b = paired h b := by
  have hg (a v : Level) : folded (-8) a ⊔ folded (-7) v = (a,v) :=
    Prod.ext (sup_eq_left.mpr (low_le a)) (sup_eq_right.mpr (low_le v))
  unfold bridgeFrame
  rw [hg, hg]
  rfl

variable {P : Type} [Lattice P] {B : Fold P (unitK s)}

def bridgeBill (T : Terms A s (1/4)) (W : Site B (queryFee s) (responseAt T))
    (h b : Level) (S : Finset Tap) :=
  (h9Base B + charge (W (decide (target ∈ S)) (decide (held ∈ S))) (bridgeFrame h b)
    (decide (extra ∈ S))) - (h9Base B + charge (W false false) (bridgeFrame h b) false)

theorem bridge_quote (hs : Narrow s) (W : Site B (queryFee s) (responseAt T))
    {a z : Level} (hz : a ≤ z) :
    quote (bridgeBill T W a z) =
      ⟨queryFee s-debt T a,queryFee s-debt T z⟩ := by
  have he (S : Finset Tap) : bridgeBill T W a z S =
      deltaCost W a z (decide (target ∈ S)) (decide (held ∈ S)) (decide (extra ∈ S)) := by
    rw [bridgeBill,frame_identity,add_sub_add_left_eq_sub]
    rfl
  have tr (k : Level) : responseAt T true k = 0 := after_query T hs k.property.1
  have fl (k : Level) : responseAt T false k = debt T k := old_debt T hs k.property.1
  unfold quote fee
  rw [he,he,he,he]
  simp [delta_identity W hz,small,large,tr,fl]
  ring

theorem bridge_critical (D : Angular T) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level} (hz : a ≤ z) :
    let F := bridgeBill T (asSite W (L := queryFee s) rfl) a z
    (quote F).early = queryFee s-debt T a ∧
    (quote F).late = queryFee s-debt T z ∧
    (quote F).late-(quote F).early = jump T a z ∧
    ((quote F).early < (quote F).late ↔ a < z ∧ (a:ℝ) < critical s) ∧
    ((quote F).early = (quote F).late ↔ z = a ∨ critical s ≤ (a:ℝ)) ∧
    (a < z → (a:ℝ) < critical s → ¬Submodular F) := by
  let F := bridgeBill T (asSite W (L := queryFee s) rfl) a z
  have he : quote F = ⟨queryFee s-debt T a,queryFee s-debt T z⟩ :=
    bridge_quote hs _ hz
  have hd : (quote F).late-(quote F).early = jump T a z := by
    rw [he,jump]; dsimp; ring
  have hi := jump_iff D hs a.property.1 (b := z) hz
  have hp : (quote F).early < (quote F).late ↔ a < z ∧ (a:ℝ) < critical s := by
    rw [← sub_pos,hd]; exact hi.1
  refine ⟨congrArg Quote.early he,congrArg Quote.late he,hd,hp,?_,?_⟩
  · change (quote F).early = (quote F).late ↔ _
    rw [eq_comm,← sub_eq_zero,hd,hi.2,Subtype.val_inj]
  · intro h₁ h₂ hf
    exact not_lt.mpr (submodular_falls hf) (hp.mpr ⟨h₁,h₂⟩)

theorem W1_critical (D : Angular T) (hs : Narrow s)
    (W : Site B (queryFee s) (responseAt T)) {a z : Level}
    (hl : 5/8 ≤ (a:ℝ)) (hu : (a:ℝ) ≤ 11/7) (hb : (z:ℝ) = 13/4-(a:ℝ)) :
    quote (bridgeBill T W a z) = ⟨queryFee s-debt T a,queryFee s⟩ ∧
    (0 < jump T a z ↔ (a:ℝ) < critical s) ∧ jump T a z = debt T a := by
  have hh : 0 ≤ (a:ℝ) := by linarith
  have hz : (a:ℝ) ≤ z := by linarith
  have hc : critical s ≤ (z:ℝ) := by linarith [(critical_bounds hs).2]
  rw [bridge_quote hs W (show a ≤ z from hz),jump,debt_free D hs hc,sub_zero,sub_zero]
  exact ⟨rfl,(cutoff D hs hh).1,rfl⟩

theorem W5_grid {U : Terms A wFiveScale (1/4)} (D : Angular U) (i : ℕ) :
    let a := (i:ℝ)/16
    U.tap (turn U (digit U X 3 (1/4)) (digit U Y 3 a) (digit U Slot.W 0 0)) (1/4) ∧
    (0 < U.fee (secondReturn U 3 a) (1/4) ↔ i ≤ 20) ∧
    (U.fee (secondReturn U 3 a) (1/4) = 0 ↔ 21 ≤ i) := by
  have hs : Narrow wFiveScale := by norm_num [wFiveScale,Narrow]
  have hh : 0 ≤ (i:ℝ)/16 := by positivity
  have hl := (critical_bounds hs).1
  have hu : critical wFiveScale < 21/16 := by rw [critical_examples.2.2]; norm_num
  refine ⟨(first_supplied U hs hh).2,?_⟩
  rw [old_debt U hs hh,(cutoff D hs hh).1,(cutoff D hs hh).2]
  by_cases hi : i ≤ 20
  · have he : (i:ℝ) ≤ 20 := by exact_mod_cast hi
    exact ⟨iff_of_true (by linarith) hi,iff_of_false (by linarith) (by omega)⟩
  · have h₂ : 21 ≤ i := by omega
    have he : 21 ≤ (i:ℝ) := by exact_mod_cast h₂
    exact ⟨iff_of_false (by linarith) hi,iff_of_true (by linarith) h₂⟩

end
end Rise
