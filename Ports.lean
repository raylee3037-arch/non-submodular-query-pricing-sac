import Marginal
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice

/-!
Two adjacent half-periods at q=2, κ log 2 = 1. P ranges over probe classes
between the floor and T₃ on this single binary port. The old list may contain
any readings not using the new variables or private seeds.
-/
namespace Rise
noncomputable section
abbrev Level := Set.Icc (0:ℝ) 3
abbrev Profile := Level × Level
def low : Level := ⟨0, by norm_num⟩
def high : Level := ⟨3, by norm_num⟩
def winH : Level := ⟨5/8, by norm_num⟩
def winB : Level := ⟨21/8, by norm_num⟩
def flat (a : Level) : Profile := (a,a)

variable {P : Type} [Lattice P] {K : ℝ}

/-- 10.12 (periodic maximum, length and join), 4.22 and §4.5 (strictness
of length on comparable probes). Constant profiles represent taps by 10.6. -/
structure Fold (P : Type) [Lattice P] (K : ℝ) where
  q : Profile → P
  len : P → ℝ
  size : ∀ f, len (q f) = ((f.1 : ℝ) + f.2) * K / 2
  join : ∀ f g, q (f ⊔ g) = q f ⊔ q g
  val : ∀ f g, len (f ⊔ g) + len (f ⊓ g) = len f + len g
  rigid : ∀ f g, f ≤ g → len f = len g → f = g

theorem folded_mono (B : Fold P K) : Monotone B.q := by
  intro x y h
  exact sup_eq_right.mp ((B.join x y).symm.trans (congrArg B.q (sup_eq_right.mpr h)))

theorem folded_meet (B : Fold P K) (x y : Profile) :
    B.q x ⊓ B.q y = B.q (x ⊓ y) := by
  symm
  apply B.rigid _ _ (le_inf (folded_mono B inf_le_left) (folded_mono B inf_le_right))
  have v := B.val (B.q x) (B.q y)
  rw [← B.join, B.size, B.size, B.size] at v
  rw [B.size]
  have coord (a b : Level) :
      ((a ⊔ b : Level) : ℝ) + ((a ⊓ b : Level) : ℝ) = (a : ℝ) + b := by
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
    · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]
  have h₁ : (((x ⊔ y).1 : Level) : ℝ) + ((x ⊓ y).1 : ℝ) = (x.1 : ℝ) + y.1 := coord x.1 y.1
  have h₂ : (((x ⊔ y).2 : Level) : ℝ) + ((x ⊓ y).2 : ℝ) = (x.2 : ℝ) + y.2 := coord x.2 y.2
  linarith only [v, congrArg (fun c : ℝ => c*K) h₁, congrArg (fun c : ℝ => c*K) h₂]

/-- For a pair F(v), G(v+y) the very same expanded body has two readings.
Raw is its value after all common deductions. The identities are the two seed
subtractions of 4.2–4.8 and s(F ∧ G) = Π(F ∨ G) from the proof of 4.22. -/
def SameBody (pair meet joinedLength : ℝ) : Prop :=
  ∃ raw sf sg sm : ℝ, pair = raw-sf-sg ∧ meet = raw-sm ∧ sm = sf+sg+joinedLength

theorem seed_balance {x y l : ℝ} (h : SameBody x y l) : x = l + y := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := h
  linarith

/-- packet L p is the full incremental cost of the old list, p(y), and
Fᵢ(vᵢ),Gᵢ(vᵢ+y) with a separate independent fresh bit vᵢ at zero per pair.
After the bridge d=v₁+v₀ is at 3, shifted uses the labels v₀+d and v₀+d+y
on its second pair. The Bool flags record the presence of d on each label. -/
structure Readings (B : Fold P K) (old : Level → ℝ) where
  packet : List (P × P) → P → ℝ
  joined : P → P → P → P → ℝ
  shifted : P → P → P → P → Bool → Bool → ℝ
  tap : ∀ a, packet [] (B.q (flat a)) = old a
  -- Retain fixed representatives. The meet witness has a separate seed,
  -- which need not coincide with that of a canonical representative.
  seed : P → ℝ
  compoundSeed : P → P → ℝ
  compoundValue : P → P → ℝ
  -- In raw, the seeds of L,p and the old background have already been deducted.
  raw : List (P × P) → P → P → P → ℝ
  pairCost : ∀ L p f g, packet ((f,g)::L) p = raw L p f g - seed f - seed g
  -- 4.22: the variable v in f(v),g(y-v) becomes the meet witness.
  meetCost : ∀ L p f g, packet L (p ⊔ (f ⊓ g)) = raw L p f g - compoundSeed f g
  atZero : ∀ f g, compoundSeed f g = compoundValue f g
  joinLength : ∀ f g, B.len (f ⊔ g) = compoundValue f g - (seed f + seed g)
  -- 6.23, invertible change of the two fresh variables. Price of d@3 by 6.19.
  separate : ∀ f g r t, joined f g r t = 3*K + shifted f g r t true true
  -- §4.3, addition of a supplied value in each bounded probe.
  addD₁ : ∀ f g r t b, shifted f g r t true b = shifted f g r t false b
  addD₂ : ∀ f g r t b, shifted f g r t b true = shifted f g r t b false
  -- Definition of the join on one port.
  regroup : ∀ f g r t, shifted f g r t false false =
    packet [(f ⊔ r, g ⊔ t)] (B.q (flat low))

variable {B : Fold P K} {old : Level → ℝ}

theorem witness_balance (W : Readings B old) (L : List (P × P)) (p f g : P) :
    SameBody (W.packet ((f,g)::L) p) (W.packet L (p ⊔ (f ⊓ g))) (B.len (f ⊔ g)) := by
  refine ⟨W.raw L p f g, W.seed f, W.seed g, W.compoundSeed f g,
    W.pairCost L p f g, W.meetCost L p f g, ?_⟩
  rw [W.atZero, W.joinLength]
  ring

theorem one_port (W : Readings B old) (L : List (P × P)) (p f g : Profile) :
    W.packet ((B.q f,B.q g)::L) (B.q p) =
      (((f ⊔ g).1 : ℝ) + (f ⊔ g).2)*K/2 + W.packet L (B.q (p ⊔ (f ⊓ g))) := by
  rw [seed_balance (witness_balance W L _ _ _), ← B.join, B.size, folded_meet, ← B.join]

def f₀ : Profile := (high,low)
def f₁ : Profile := (low,high)
def g₀ (h b : Level) : Profile := (h,b)
def g₁ (h b : Level) : Profile := (b,h)

def outside (W : Readings B old) (h b : Level) (bridgeOn : Bool) : ℝ :=
  if bridgeOn then W.joined (B.q f₀) (B.q (g₀ h b)) (B.q f₁) (B.q (g₁ h b))
  else W.packet [(B.q f₀,B.q (g₀ h b)), (B.q f₁,B.q (g₁ h b))] (B.q (flat low))

theorem low_le (h : Level) : low ≤ h := h.property.1
theorem le_high (h : Level) : h ≤ high := h.property.2

theorem no_bridge (W : Readings B old) (h b : Level) :
    outside W h b false = (3 + (b:ℝ))*K + old h := by
  have hj₀ : f₀ ⊔ g₀ h b = (high,b) :=
    Prod.ext (sup_eq_left.mpr (le_high h)) (sup_eq_right.mpr (low_le b))
  have hj₁ : f₁ ⊔ g₁ h b = (b,high) :=
    Prod.ext (sup_eq_right.mpr (low_le b)) (sup_eq_left.mpr (le_high h))
  have hm₀ : f₀ ⊓ g₀ h b = (h,low) :=
    Prod.ext (inf_eq_right.mpr (le_high h)) (inf_eq_left.mpr (low_le b))
  have hm₁ : f₁ ⊓ g₁ h b = (low,h) :=
    Prod.ext (inf_eq_left.mpr (low_le b)) (inf_eq_right.mpr (le_high h))
  have he : (flat low ⊔ (h,low)) ⊔ (low,h) = flat h := by
    apply Prod.ext
    · change (low ⊔ h) ⊔ low = h
      rw [sup_eq_right.mpr (low_le h), sup_eq_left.mpr (low_le h)]
    · change (low ⊔ low) ⊔ h = h
      rw [sup_idem, sup_eq_right.mpr (low_le h)]
  unfold outside
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [one_port, one_port, hj₀, hj₁, hm₀, hm₁, he, W.tap]
  simp only [high]
  ring

theorem with_bridge (W : Readings B old) {h b : Level} (hb : h ≤ b) :
    outside W h b true = 6*K + old b := by
  have hf : f₀ ⊔ f₁ = flat high :=
    Prod.ext (sup_eq_left.mpr (low_le high)) (sup_eq_right.mpr (low_le high))
  have hg : g₀ h b ⊔ g₁ h b = flat b :=
    Prod.ext (sup_eq_right.mpr hb) (sup_eq_left.mpr hb)
  have h₁ : flat b ≤ flat high := ⟨le_high b, le_high b⟩
  have h₂ : flat low ≤ flat b := ⟨low_le b, low_le b⟩
  unfold outside
  simp only [↓reduceIte]
  rw [W.separate, W.addD₁, W.addD₂, W.regroup, ← B.join, ← B.join, hf, hg, one_port,
    sup_eq_left.mpr h₁, inf_eq_right.mpr h₁, sup_eq_right.mpr h₂, W.tap]
  simp only [flat, high]
  ring

/-- In the original coordinates, vᵢ=nᵢ+e. The visible mask is e+y and d
is visible, both at 3. Removing their sum from G preserves its reading. -/
theorem port_coordinates (n₀ n₁ e d y : Bool) :
    let v₀ := n₀ ^^ e
    let v₁ := n₁ ^^ e
    ((v₀ ^^ e) = n₀) ∧ ((v₁ ^^ e) = n₁) ∧
    (((n₀ ^^ d) ^^ ((e ^^ y) ^^ d)) = (v₀ ^^ y)) ∧
    (((n₁ ^^ d) ^^ ((e ^^ y) ^^ d)) = (v₁ ^^ y)) ∧
    ((v₀ ^^ v₁) = (n₀ ^^ n₁)) ∧ ((v₀ ^^ (v₀ ^^ v₁)) = v₁) := by
  revert n₀ n₁ e d y
  decide

/-- H9 on each half: knowing all three labels determines y. Conversely,
after changing to the first two independent labels, y supplies the third.
The three-way change of variables keeps all original labels recoverable. -/
theorem h9_labels (n m e d y : Bool) :
    let u := n ^^ e
    let v := m ^^ d
    let mask := e ^^ y
    let third := n ^^ m
    ((u ^^ v ^^ third ^^ mask ^^ d) = y) ∧
    ((u ^^ v ^^ y ^^ mask ^^ d) = third) ∧
    (((u ^^ (mask ^^ y)) = n) ∧ ((v ^^ d) = m) ∧ ((mask ^^ y) = e)) := by
  revert n m e d y
  decide

end
end Rise
