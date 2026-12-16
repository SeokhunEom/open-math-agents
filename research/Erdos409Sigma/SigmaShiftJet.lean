import SigmaShiftTransfer

/-! Compare two shifts over the same source and destination. Their rational expressions agree identically and thus have the same value and slope at zero. -/

namespace SigmaShift
noncomputable section
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {q a r b : L}
local notation "ι" => algebraMap K L

variable {F : IntermediateField K L}

def Move.bot (m : Move K) (y : L) : L[X] :=
  (X+C (ι m.s))^2*C (phi y)-X^2*C (m.quad y)

def Move.top (m : Move K) (y : L) : L[X] :=
  C ((1+ι m.h*phi y)*m.quad y)-C (phi y)*(C (ι m.g)+C (ι m.k)*(X+C (ι m.s))^2)

def Move.val (m : Move K) (y : L) : L :=
  (1+ι m.h*phi y)*m.quad y - phi y*(ι m.g+ι m.k*(ι m.s)^2)

lemma Move.cross {m n : Move K} (u : base q a r b)
    (v : m.Matches q a r b) (w : n.Matches q a r b)
    (x : q ∈ F) (t : Transcendental F r) :
    m.bot (⟨q,x⟩ : F)*n.top (⟨q,x⟩ : F) = n.bot (⟨q,x⟩ : F)*m.top (⟨q,x⟩ : F) := by
  let y : F := ⟨q,x⟩
  have g (l : Move K) (a' : l.Matches q a r b) :
      b*aeval r (l.bot y) = aeval r (l.top y) := by
    simp only [bot,top,quad,phi,map_mul,map_sub,map_add,map_one,map_pow,aeval_X,aeval_C]
    exact identity l u a'
  apply transcendental_iff_injective.mp t
  change aeval r (m.bot y*n.top y)=aeval r (n.bot y*m.top y)
  rw [map_mul,map_mul,←g n w,←g m v]
  ring

lemma compare {m n : Move K} (y : L) (z : phi y ≠ 0) [CharZero L]
    (e : m.bot y*n.top y=n.bot y*m.top y) :
    (ι m.s)^2*n.val y=(ι n.s)^2*m.val y ∧
    ι m.s*n.val y-(ι m.s)^2*ι n.s*phi y*ι n.k=
      ι n.s*m.val y-(ι n.s)^2*ι m.s*phi y*ι m.k := by
  constructor
  · have g := congrArg (Polynomial.eval (0:L)) e
    simp [Move.bot,Move.top] at g
    apply mul_left_cancel₀ z
    unfold Move.val
    linear_combination g
  · have g := congrArg (fun P : L[X] => (derivative P).eval 0) e
    simp [Move.bot,Move.top,derivative_mul,derivative_pow] at g
    apply mul_left_cancel₀ (mul_ne_zero (show (2:L)≠0 by norm_num) z)
    unfold Move.val
    linear_combination g

#print axioms Move.cross
#print axioms compare
end
end SigmaShift
