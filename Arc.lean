import SingleGate

/-!
Distances in the following modules are measured in units of s along the line of n'.
x on the left port runs from 0 to 2s². The right port is B ∓ y, the output is C-z.
For the return gate the physical axis is reflected. Density is even.
-/
namespace Rise
noncomputable section
open Real

structure Beam where
  base : ℝ
  slope : ℝ

def Beam.eval (b : Beam) (x : ℝ) : ℝ := b.base + b.slope*x
instance : CoeFun Beam (fun _ => ℝ → ℝ) := ⟨Beam.eval⟩
def level (a : ℝ) : Beam := ⟨a,0⟩
def Beam.lowerBy (g : Beam) (d : ℝ) : Beam := ⟨g.base-d,g.slope⟩
def Beam.minus (f g : Beam) : Beam := ⟨f.base-g.base,f.slope-g.slope⟩
def Beam.flip (f : Beam) (c : ℝ) : Beam := ⟨f c, -f.slope⟩

@[simp] theorem eval_zero (f : Beam) : f 0 = f.base := by simp [Beam.eval]
@[simp] theorem level_eval (a x : ℝ) : level a x = a := by simp [level, Beam.eval]
@[simp] theorem lower_eval (f : Beam) (d x : ℝ) : f.lowerBy d x = f x-d := by
  simp only [Beam.lowerBy, Beam.eval]; ring
@[simp] theorem minus_eval (f g : Beam) (x : ℝ) : f.minus g x = f x-g x := by
  simp only [Beam.minus, Beam.eval]; ring
@[simp] theorem flip_eval (f : Beam) (c z : ℝ) : f.flip c z = f (c-z) := by
  simp only [Beam.flip, Beam.eval]; ring

inductive Way | go | back
def spanS (s : ℝ) := 2*s^2
def edgeB (s : ℝ) : Way → ℝ | .go => 2+2*s^2 | .back => 4/3
def edgeC (s : ℝ) := 1+2*s^2
def edgeY (s : ℝ) (d : Way) (y : ℝ) :=
  edgeB s d + match d with | .go => -y | .back => y
def originS (s : ℝ) : Way → ℝ | .go => -1-s^2 | .back => -(s^2)
def localMass (s : ℝ) (d : Way) (x k : ℝ) := mass (s*(originS s d + x)) (s*k)
def portion (s : ℝ) (d : Way) := 1-edgeC s / edgeB s d

theorem span_bounds {s : ℝ} (hs : Narrow s) : 0 < spanS s ∧ spanS s ≤ 1/128 := by
  unfold spanS
  constructor <;> linarith [small_square hs]

theorem edge_bounds {s : ℝ} (hs : Narrow s) (d : Way) :
    4/3 ≤ edgeB s d ∧ edgeB s d ≤ 3 ∧ 1 ≤ edgeC s ∧ edgeC s ≤ 129/128 ∧
    1 ≤ edgeB s d - spanS s ∧ -2 ≤ originS s d ∧ originS s d ≤ 0 := by
  cases d <;> simp only [edgeB, edgeC, spanS, originS] <;>
    repeat' first | constructor | linarith [small_square hs]

theorem portion_bounds {s : ℝ} (hs : Narrow s) (d : Way) :
    1/8 ≤ portion s d ∧ portion s d ≤ 7/8 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := edge_bounds hs d
  have hb : 0 < edgeB s d := by linarith
  unfold portion
  constructor
  · rw [le_sub_comm, div_le_iff₀ hb]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hb]
    linarith

theorem localMass_bounds {s x k : ℝ} (hs : Narrow s) (d : Way) (hk : 0 < k)
    (hl : 0 ≤ x) (hr : x ≤ 4) (hb : k ≤ 1) :
    s*k/2 ≤ localMass s d x k ∧ localMass s d x k ≤ s*k := by
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := edge_bounds hs d
  have ha : |originS s d + x| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hu : |s*(originS s d+x)| + s*k ≤ 1/2 := by
    rw [abs_mul, abs_of_pos hs.1]
    linarith [hs.2, mul_le_mul_of_nonneg_left ha hs.1.le, mul_le_mul_of_nonneg_left hb hs.1.le]
  have hm : invMass (|s*(originS s d+x)| + s*k) ≤ 2 := by
    refine (inv_increases (y := 1/2) ?_).trans ((mass_bound _).trans ?_)
    · rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_pos hs.1 hk).le)]
      exact hu
    · norm_num [upperMassFactor]
  exact ⟨(div_le_div_of_nonneg_left (mul_pos hs.1 hk).le (invMass_positive _) hm).trans
    (mass_bounds (mul_pos hs.1 hk)).1, (mass_bounds (mul_pos hs.1 hk)).2⟩

/-- A short input interval [x-k,x+k] and a right interval of radius r
abutting the chosen end. Z is centred r from its chosen endpoint. -/
structure Patch (s : ℝ) where
  x : ℝ
  k : ℝ
  r : ℝ
  pos : 0 < k
  left : k ≤ x
  right : x+k ≤ spanS s
  size : k ≤ r
  limit : r ≤ s^2

variable {s : ℝ} (d : Way) (D : Patch s)
def Patch.y (D : Patch s) (d : Way) := edgeY s d D.r
def Patch.z (D : Patch s) := edgeC s - D.r
def Patch.m (D : Patch s) (d : Way) := (D.y d - D.z)/(D.y d - D.x)
def Patch.w (D : Patch s) (d : Way) := D.m d*D.k + (1-D.m d)*D.r
def Patch.a (D : Patch s) (d : Way) := localMass s d D.x D.k
def Patch.b (D : Patch s) (d : Way) := localMass s d (D.y d) D.r
theorem Patch.pr (D : Patch s) : 0 < D.r := D.pos.trans_le D.size

theorem patch_coords (hs : Narrow s) :
    0 < D.x ∧ D.x ≤ 1/128 ∧ 5/4 ≤ D.y d ∧ D.y d ≤ 4 ∧
    1 ≤ D.z ∧ D.z ≤ 129/128 ∧ 1 ≤ D.y d - D.x ∧ D.r ≤ 1/256 := by
  have hp := D.pos
  have hl := D.left
  have hr := D.right
  have hv := D.limit
  have hpr := D.pr
  cases d <;> simp only [Patch.y,edgeY,edgeB,Patch.z,edgeC] <;>
    repeat' first | constructor | linarith only [hp,hl,hr,hv,hpr,span_bounds hs,small_square hs]

theorem patch_weight (hs : Narrow s) :
    1/8 ≤ D.m d ∧ D.m d ≤ 7/8 ∧ D.m d*D.x + (1-D.m d)*D.y d = D.z := by
  obtain ⟨hx,hu,hy,hy',hz,hz',hd,_⟩ := patch_coords d D hs
  have hp : 0 < D.y d - D.x := by linarith
  have he : D.m d * (D.y d - D.x) = D.y d - D.z := div_mul_cancel₀ _ hp.ne'
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith), by linarith⟩

theorem patch_width (hs : Narrow s) :
    0 < D.w d ∧ D.w d ≤ D.r ∧
    D.x+D.k < D.z-D.w d ∧ D.z+D.w d < D.y d-D.r := by
  obtain ⟨hx,hu,hy,_,_,hz',hd,hr⟩ := patch_coords d D hs
  have h := patch_weight d D hs
  have h₁ : 0 < D.m d := by linarith
  have h₂ : 0 < 1-D.m d := by linarith
  have he : 0 < D.w d := add_pos (mul_pos h₁ D.pos) (mul_pos h₂ D.pr)
  have hh : D.w d ≤ D.r := by
    unfold Patch.w
    linarith only [mul_le_mul_of_nonneg_left D.size h₁.le]
  exact ⟨he,hh,by linarith [D.size,(patch_coords d D hs).2.2.2.2.1],by linarith⟩

theorem patch_cover (hs : Narrow s) {x y : ℝ} (hx : band D.x D.k x)
    (hy : band (D.y d) D.r y) :
    band D.z (D.w d) (D.m d*x+(1-D.m d)*y) := by
  obtain ⟨hm,hn,he⟩ := patch_weight d D hs
  have h₁ : 0 ≤ D.m d := by linarith
  have h₂ : 0 ≤ 1-D.m d := by linarith
  unfold Patch.w
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_left hx.1 h₁, mul_le_mul_of_nonneg_left hy.1 h₂]
  · linarith only [he, mul_le_mul_of_nonneg_left hx.2 h₁, mul_le_mul_of_nonneg_left hy.2 h₂]

def AllowedWeight (D : Patch s) (d : Way) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ ∃ x y, band D.x D.k x ∧ band (D.y d) D.r y ∧
      band D.z (D.w d) (t*x+(1-t)*y)

theorem weight_enclosure (hs : Narrow s) {t : ℝ} (ht : AllowedWeight D d t) :
    D.m d - 2*D.r ≤ t ∧ t ≤ D.m d + 2*D.r := by
  obtain ⟨hl,hu,x,y,hx,hy,hz⟩ := ht
  have hk := D.size
  have hw := (patch_width d D hs).2.1
  have hm := (patch_weight d D hs).2.2
  have hd := (patch_coords d D hs).2.2.2.2.2.2.1
  have h₁ : D.x - D.r ≤ x := by linarith [hx.1]
  have h₂ : x ≤ D.x + D.r := by linarith [hx.2]
  have h₃ := sub_nonneg.mpr hu
  constructor
  · by_contra! hb
    linarith only [mul_le_mul_of_nonneg_left h₁ hl, mul_le_mul_of_nonneg_left hy.1 h₃,
      hz.2,hw,hm,hb,mul_le_mul_of_nonneg_left hd (show 0 ≤ D.m d - t by linarith [D.pr])]
  · by_contra! hb
    linarith only [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_left hy.2 h₃,
      hz.1,hw,hm,hb,mul_le_mul_of_nonneg_left hd (show 0 ≤ t - D.m d by linarith [D.pr])]

end
end Rise
