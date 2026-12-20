import SigmaForkFlowVanish

/-! Two cyclotomic square transitions in nested spaces invariant under a bracket. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}

structure Model (L : SigmaWeight.Bracket F K) (V W : Submodule F K)
    (q r y b x a c A B : K) (s : F) : Prop where
  act : Action L V W
  qv : q∈V
  rv : r∈V
  yv : y∈V
  bw : b∈W
  xw : x∈W
  aw : a∈W
  cw : c∈W
  step : b*r^2+1=a*(q^2+q+1)
  alt : x*y^2+1=c*((s • q)^2+s • q+1)
  scale : s≠0
  nA : A≠0
  nB : B≠0
  dA : L.act q A=0
  dB : L.act q B=0
  left : L.act q (b*r^2)=A*(r*y)
  right : L.act q (x*y^2)=B*(y*r)
  before : b*L.act q (L.act q b)≠(L.act q b)^2
  move : r*L.act q (L.act q r)≠(L.act q r)^2
  vary : y*L.act q (L.act q y)≠(L.act q y)^2
  next : L.act q x≠0

lemma not_fixed (n : a*D (D a)≠(D a)^2) : D a≠0 := by
  intro h
  apply n
  rw [h,D.map_zero,mul_zero,zero_pow (by decide : 2≠0)]

lemma nonzero (h : D a≠0) : a≠0 := by intro e;rw [e,D.map_zero] at h;contradiction

variable [CharZero F] [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem Model.zero (h : Model L V W q r y b x a c A B s) :
    b∈part (L.act q) 0 ∧ x∈part (L.act q) 0 ∧
    r∈part (L.act q) 0 ∧ y∈part (L.act q) 0 := by
  have ir := nonzero (not_fixed h.move)
  have iy := nonzero (not_fixed h.vary)
  have d : Outputs (L.act q) A B b r x y := by
    refine ⟨h.dA,h.dB,h.nA,h.nB,nonzero (not_fixed h.before),ir,nonzero h.next,
      iy,h.left,h.right,h.before,?_,?_⟩
    · intro o u
      exact h.move (one_side h.act h.qv h.rv h.bw h.aw (one_ne_zero : (1:F)≠0)
        (by simpa using h.step) ir u)
    · intro o u
      exact h.vary (one_side h.act h.qv h.yv h.xw h.cw h.scale h.alt iy u)
  have j := h.act.high _ h.qv
  have k := h.act.low _ h.qv
  exact zero_weights d (contains j h.bw) (contains k h.rv) (contains j h.xw) (contains k h.yv)

#print axioms not_fixed
#print axioms nonzero
#print axioms Model.zero
end
end SigmaForkFlow
