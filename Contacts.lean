import Combined

/-!
Piecewise constant windows in the actual log₂ radius, and the finite maps
used before applying the SAC rules. Half-band k means [k/2,(k+1)/2).
Both halves include their left endpoint. A period shift adds exactly 2 to k.
-/
namespace Rise
noncomputable section
open Tap Real

def half (k : ℤ) (a : Level) (x : ℝ) : Level :=
  if (k:ℝ)/2 ≤ x ∧ x < ((k:ℝ)+1)/2 then a else low

def phase (k : ℤ) (a : Level) (i : ℤ) := if k%2 = i%2 then a else low
def folded (k : ℤ) (a : Level) : Profile := (phase k a 0, phase k a 1)

theorem half_eval {t : ℝ} (ht : 0 ≤ t) (hs : t < 1/2) (i k n : ℤ) (a : Level) :
    half k a ((i:ℝ)/2 + t + n) = if k = i+2*n then a else low := by
  unfold half
  have hi : (k:ℝ)/2 ≤ (i:ℝ)/2 + t + n ∧ (i:ℝ)/2 + t + n < ((k:ℝ)+1)/2 ↔
      k = i+2*n := by
    constructor
    · rintro ⟨hl,hu⟩
      have h₁ : k < i+2*n+1 := by
        exact_mod_cast (show (k:ℝ) < (i:ℝ)+2*n+1 by linarith)
      have h₂ : i+2*n < k+1 := by
        exact_mod_cast (show (i:ℝ)+2*n < (k:ℝ)+1 by linarith)
      omega
    · intro hk
      subst k
      push_cast
      constructor <;> linarith
  simp only [hi]

theorem periodic_max {t : ℝ} (ht : 0 ≤ t) (hs : t < 1/2) (i k : ℤ) (a : Level) :
    IsGreatest (Set.range fun n : ℤ => half k a ((i:ℝ)/2 + t + n)) (phase k a i) := by
  constructor
  · refine ⟨(k-i)/2, ?_⟩
    dsimp only
    rw [half_eval ht hs]
    unfold phase
    split_ifs <;> first | rfl | omega
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rw [half_eval ht hs]
    unfold phase
    split_ifs <;> first | exact le_rfl | exact low_le _ | omega

/-- All the raw half-bands of I1, H9 and W1 have k in [-10,-6].
With κ log 2 = 1, SAC's descent bound is r·height ≤ 1. -/
theorem descent {k : ℤ} (hk : k ≤ -6) (a : Level) (x : ℝ) :
    (2:ℝ)^x * (half k a x : ℝ) < 1 := by
  unfold half
  split
  · next hx =>
      have hk' : (k:ℝ) ≤ -6 := by exact_mod_cast hk
      have h : (2:ℝ)^x ≤ 1/4 := by
        calc
          _ ≤ (2:ℝ)^(-(2:ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hx.2])
          _ = _ := by rw [Real.rpow_neg (by norm_num)]; norm_num
      have hh : 0 ≤ (2:ℝ)^x := by positivity
      have ha : (a:ℝ) ≤ 3 := a.property.2
      linarith [mul_le_mul_of_nonneg_left ha hh]
  · simp [low]

/-- The three bottom bits are independent coordinates of the original
eight labels. Only the first two remain in the quotient used in the gates. -/
def pack (x y z : Fin 2) : Fin 8 := ⟨x.val+2*y.val+4*z.val, by omega⟩
def beta (x : Fin 2) : Fin 4 := ⟨2*x.val, by omega⟩
def red2 (x : Fin 4) : Fin 2 := ⟨x.val%2, by omega⟩
def lift2 (x : Fin 2) : Fin 4 := ⟨x.val, by omega⟩
def red4 (x : Fin 8) : Fin 4 := ⟨x.val%4, by omega⟩

theorem labels8 :
    (∀ x : Fin 8, ∃ a b c, pack a b c = x) ∧
    (∀ a b c d e f, pack a b c = pack d e f → a = d ∧ b = e ∧ c = f) ∧
    (∀ a b c, red4 (pack a b c) = lift2 a + beta b) ∧
    (∀ x y, red4 (x+y) = red4 x + red4 y ∧ red4 (x*y) = red4 x * red4 y) := by
  decide

theorem labels4 :
    (∀ x y, beta x = beta y → x = y) ∧
    (∀ x y, beta (x+y) = beta x + beta y ∧ beta x * beta y = 0) ∧
    (∀ x, red2 (lift2 x) = x ∧ red2 (beta x) = 0) ∧
    (∀ x y, red2 (x+y) = red2 x + red2 y ∧ red2 (x*y) = red2 x * red2 y) ∧
    (∀ x y, beta x * y = beta (x * red2 y) ∧ y * beta x = beta (red2 y * x)) := by
  decide

/-- The original variables and both independent mask labels are preserved.
In each half F,G are bounded by 3. After cancelling the known e+y and d
their two inputs become (vᵢ, vᵢ+y). -/
theorem contact_labels (n₀ n₁ e d y : Bool) :
    let a := e ^^ y
    let v₀ := n₀ ^^ e
    let v₁ := n₁ ^^ e
    ((a ^^ y) = e) ∧ ((v₀ ^^ (a ^^ y)) = n₀) ∧ ((v₁ ^^ (a ^^ y)) = n₁) ∧
    (((n₀ ^^ d) ^^ (a ^^ d)) = (v₀ ^^ y)) ∧
    (((n₁ ^^ d) ^^ (a ^^ d)) = (v₁ ^^ y)) ∧
    ((n₀ ^^ n₁) = (v₀ ^^ v₁)) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := port_coordinates n₀ n₁ e d y
  have he : ∀ e y : Bool, (e ^^ y ^^ y) = e := by decide
  exact ⟨he e y, by rw [he]; exact h₀, by rw [he]; exact h₁,h₂,h₃,h₄.symm⟩

/-- In H9 the third label on each half is interchangeable with the low
Y bit, given the first two labels and both masks. -/
theorem h9_halves :
    folded (-10) high = folded (-8) high ∧
    folded (-9) high = folded (-7) high ∧
    folded (-8) high ⊔ folded (-7) high = flat high := by
  refine ⟨rfl, rfl, ?_⟩
  exact Prod.ext (sup_eq_left.mpr (low_le high)) (sup_eq_right.mpr (low_le high))

structure Frame where
  left₀ : Profile
  right₀ : Profile
  left₁ : Profile
  right₁ : Profile

def I1 : Frame := ⟨folded (-10) high,folded (-7) high,folded (-9) high,folded (-6) high⟩
def W1 : Frame := ⟨folded (-10) high, folded (-8) winH ⊔ folded (-7) winB,
  folded (-9) high, folded (-8) winB ⊔ folded (-7) winH⟩

def paired (h b : Level) : Frame := ⟨f₀,g₀ h b,f₁,g₁ h b⟩

theorem original_frames : I1 = paired low high ∧ W1 = paired winH winB := by
  have hg (a b : Level) : folded (-8) a ⊔ folded (-7) b = (a,b) :=
    Prod.ext (sup_eq_left.mpr (low_le a)) (sup_eq_right.mpr (low_le b))
  exact ⟨rfl, by unfold W1; rw [hg, hg]; rfl⟩

variable {P : Type} [Lattice P] {K L : ℝ} {B : Fold P K} {c : Bool → ℝ → ℝ}

/-- Once each label has the same half-profile, h9_labels transforms the
third into Y on that half. The four independent labels then separate. -/
def h9Base (B : Fold P K) :=
  2*(B.len (B.q (folded (-10) high)) + B.len (B.q (folded (-9) high))) +
    B.len (B.q (folded (-8) high ⊔ folded (-7) high))

theorem h9_price (B : Fold P K) : h9Base B = 9*K := by
  rw [h9Base, h9_halves.2.2, B.size, B.size, B.size]
  change 2 * ((3+0)*K/2 + (0+3)*K/2) + (3+3)*K/2 = 9*K
  ring

def charge {old : Level → ℝ} (W : Readings B old) (f : Frame) (j : Bool) :=
  if j then W.joined (B.q f.left₀) (B.q f.right₀) (B.q f.left₁) (B.q f.right₁)
  else W.packet [(B.q f.left₀,B.q f.right₀),(B.q f.left₁,B.q f.right₁)] (B.q (flat low))

def originalQ (W : Site B L c) (S : Finset Tap) :=
  charge (W (decide (extra ∈ S)) (decide (held ∈ S))) I1 (decide (target ∈ S)) -
    charge (W false false) I1 false

def originalAC (W : Site B L c) (S : Finset Tap) :=
  (h9Base B + charge (W (decide (target ∈ S)) (decide (held ∈ S))) W1 (decide (extra ∈ S))) -
    (h9Base B + charge (W false false) W1 false)

theorem original_bills (W : Site B L c) :
    originalQ W = qBill W ∧ originalAC W = acBill W := by
  constructor
  · funext S
    unfold originalQ
    rw [original_frames.1]
    rfl
  · funext S
    unfold originalAC
    rw [original_frames.2, add_sub_add_left_eq_sub]
    rfl

variable {A : Family} [∀ n i, AddCommGroup (A n i)]
open Slot

/-- All the first returns in AB1 are already supplied, independently of
the second Y digit. Thus they can stay in the background of AC3. -/
theorem first_installed (T : Terms A (1/128) (1/4)) {b : ℝ} (hb : 0 ≤ b) :
    T.tap (turn T (digit T X 3 (1/4)) (digit T Y 3 b) (digit T W 0 0)) (1/4) := by
  have hw := digit_base T (i := W) (a := 0) (b := 0) le_rfl le_rfl
  rw [show digit T Y 3 b = T.lift Y 0 3 + T.dbl Y (T.leaf Y 1 b) from rfl,
    split_right, red_digit, red_digit]
  apply T.add
  · exact turn_supply T (digit_base T (by norm_num) (by norm_num)) (T.at_lift _ _ _) hw
      (pass_right (c := 7/5) (by norm_num) (by norm_num [fwd]))
      (pass_left (by norm_num) (by norm_num [bwd]))
  · exact T.at_dbl (turn_supply T (T.at_leaf X 0 3) (T.lower (T.at_leaf Y 1 b) hb)
      (T.at_leaf W 0 0) (pass_left (c := 7/5) (by norm_num) (by norm_num [fwd]))
      (pass_left (by norm_num) (by norm_num [bwd])))

/-- For the two independent coordinates, SAC gives h·ω log 2 at a tap
of height h. Start with the two angular masses distinct. Conditioning on
these taps leaves precisely the charge of the held term, if present. -/
def digitList (s start finish : ℝ) (resp : Bool → ℝ → ℝ) (l d : Bool) (h : Level) :=
  ((if l then finish else start) * (mass (-s) (s^3) * log 2) +
    (h:ℝ) * (mass s (s^3) * log 2)) -
    start * (mass (-s) (s^3) * log 2) + (if d then resp l h else 0)

abbrev DigitSite {s : ℝ} (D : Fold P (unitK s)) (start finish : ℝ)
    (resp : Bool → ℝ → ℝ) := ∀ l d, Readings D (digitList s start finish resp l d)

theorem digit_price {s start finish : ℝ} (hl : (finish-start)*unitK s = L)
    (resp : Bool → ℝ → ℝ) (l d : Bool) :
    digitList s start finish resp l d = oldList (unitK s) L resp l d := by
  funext h
  rw [digitList, mass_reflect, oldList, ← hl]
  cases l <;> simp only [unitK, Bool.false_eq_true, ↓reduceIte] <;> ring

def asSite {s start finish : ℝ} {D : Fold P (unitK s)}
    (W : DigitSite D start finish c) (hl : (finish-start)*unitK s = L) :
    Site D L c := fun l d => (digit_price hl c l d) ▸ W l d

theorem q_digit_price (s : ℝ) : (1/4-0)*unitK s = unitK s/4 := by ring

/-- Verify the affine coordinate used in 6.10 and the mixed-floor shifts
even when the first and second input sectors are in descending order. -/
def localCoord (G : SectorGate) (x : ℝ) := (x-G.y)/(G.x-G.y)

theorem coord_band {G : SectorGate} (hg : Legal G) (p x : ℝ) :
    band p G.e (localCoord G x) ↔ band (G.y+p*(G.x-G.y)) G.w x := by
  have hp : 0 < |G.x-G.y| := pos_of_mul_pos_right
    (show 0 < G.e * |G.x-G.y| by rw [hg.2.2.1]; exact hg.1) hg.2.1.le
  have hd := abs_pos.mp hp
  have he : localCoord G x - p = (x-(G.y+p*(G.x-G.y)))/(G.x-G.y) := by
    unfold localCoord
    field_simp
    ring
  have hb (a b t : ℝ) : band a b t ↔ |t-a| ≤ b := by
    rw [band,abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hb,hb,he,abs_div,div_le_iff₀ hp,hg.2.2.1]

theorem physical_pass {G : SectorGate} (hg : Legal G) {a b c t x y : ℝ}
    (h : Pass G a b c) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : band G.x G.w x) (hy : band G.y G.w y)
    (hz : band G.z G.w (t*x+(1-t)*y)) : c ≤ t*a+(1-t)*b := by
  apply h t (localCoord G x) (localCoord G y) ht hu
  · rw [coord_band hg, show G.y+1*(G.x-G.y) = G.x by ring]
    exact hx
  · rw [coord_band hg, zero_mul, add_zero]
    exact hy
  · have he : t*localCoord G x + (1-t)*localCoord G y =
        localCoord G (t*x+(1-t)*y) := by unfold localCoord; ring
    rw [he,coord_band hg, show G.y+G.m*(G.x-G.y) = G.z by
      rw [← hg.2.2.2.1]; ring]
    exact hz

/-- End points with the physical window offsets instead of a postulated tariff. -/
theorem Q_contacts {β : ℝ} (hβ : β = 1/4 ∨ β = 19/64)
    (T : Terms A (1/16) β) {C : ChainRules ((1/16)^3)} (pc : Products T C)
    {D : Fold P (unitK (1/16))}
    (W : DigitSite D 0 (1/4) (qResponse T)) :
    Result (originalQ (asSite W (q_digit_price _))) (unitK (1/16)/4) (3*unitK (1/16))
      (qResponse T false 0) (0.0253*unitK (1/16)) := by
  rw [(original_bills (asSite W (q_digit_price _))).1]
  exact Q_SAC hβ T pc _

theorem AC3_contacts (T : Terms A (1/128) (1/4)) {C : ChainRules ((1/128)^3)}
    (pc : Products T C) {D : Fold P (unitK (1/128))}
    (W : DigitSite D 3 liftHeight (acResponse T)) :
    Result (originalAC (asSite W rfl)) (19*unitK (1/128)/8) (raisePrice (unitK (1/128)))
      (acResponse T false (5/8)) (0.033117*unitK (1/128)) := by
  rw [(original_bills (asSite W rfl)).2]
  exact AC3_SAC T pc _

end
end Rise
