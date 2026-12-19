import Physical

/-!
Agreement of the endpoint chart with the original four physical sectors.
Real coordinate x in a chart denotes the direction s·(origin+x), with
a reflection on the return chart. The same chart is used at both ends
of an intermediate port.
-/
namespace Rise
noncomputable section
open Slot

def center (s : ℝ) : Slot → ℝ
  | .X => -s
  | .Y => s
  | .J => 0
  | .W => -(s/(1-1/4))

def pointAt (s : ℝ) (i : Slot) (x : ℝ) :=
  match i with
  | .X => center s i - s^3 + s*x
  | _ => center s i + s^3 - s*x

def realPoint (s : ℝ) (d : Way) (x : ℝ) :=
  match d with
  | .go => s*(originS s d+x)
  | .back => -(s*(originS s d+x))

variable {s : ℝ}

theorem sector_iff (hs : Narrow s) (i : Slot) (x : ℝ) :
    band (center s i) (s^3) (pointAt s i x) ↔ inside s x := by
  have hp := hs.1
  have hx : 0 ≤ s*x ↔ 0 ≤ x := mul_nonneg_iff_of_pos_left hp
  have hu : s*x ≤ 2*s^3 ↔ x ≤ spanS s := by
    rw [show 2*s^3 = s*spanS s by unfold spanS;ring,mul_le_mul_iff_right₀ hp]
  unfold inside
  rw [← hx,← hu]
  cases i <;> simp only [pointAt,band] <;> constructor <;>
    rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem chart_go (s x y z : ℝ) :
    realPoint s .go x = pointAt s X x ∧
    realPoint s .go (edgeY s .go y) = pointAt s Y y ∧
    realPoint s .go (edgeC s-z) = pointAt s J z := by
  simp only [realPoint,pointAt,center,edgeY,edgeC,edgeB,originS]
  exact ⟨by ring,by ring,by ring⟩

theorem chart_back (s x y z : ℝ) :
    realPoint s .back x = pointAt s J x ∧
    realPoint s .back (edgeY s .back y) = pointAt s W y ∧
    realPoint s .back (edgeC s-z) = pointAt s X z := by
  simp only [realPoint,pointAt,center,edgeY,edgeC,edgeB,originS]
  exact ⟨by ring,by ring,by ring⟩

theorem chart_reuse (s z : ℝ) :
    realPoint s .go (edgeC s-z) = realPoint s .back z ∧
    realPoint s .back (edgeC s-z) = realPoint s .go z := by
  exact ⟨(chart_go s z z z).2.2.trans (chart_back s z z z).1.symm,
    (chart_back s z z z).2.2.trans (chart_go s z z z).1.symm⟩

theorem chart_affine (s : ℝ) (d : Way) (l x y : ℝ) :
    realPoint s d (l*x+(1-l)*y) =
      l*realPoint s d x+(1-l)*realPoint s d y := by
  cases d <;> simp only [realPoint] <;> ring

theorem chart_mass (s : ℝ) (d : Way) (x k : ℝ) :
    mass (realPoint s d x) (s*k) = localMass s d x k := by
  cases d
  · rfl
  · exact mass_reflect _ _

theorem chart_subinterval (hs : Narrow s) (d : Way) (x k u : ℝ) :
    band (realPoint s d x) (s*k) (realPoint s d u) ↔ band x k u := by
  have hp := hs.1
  unfold band
  have h₁ : s*(x-k) ≤ s*u ↔ x-k ≤ u := mul_le_mul_iff_right₀ hp
  have h₂ : s*u ≤ s*(x+k) ↔ u ≤ x+k := mul_le_mul_iff_right₀ hp
  rw [← h₁,← h₂]
  cases d <;> simp only [realPoint] <;> constructor <;>
    rintro ⟨a,b⟩ <;> constructor <;> linarith

end
end Rise
