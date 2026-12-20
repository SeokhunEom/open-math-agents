import SigmaSpinIdentities

/-! The two critical equations are polynomial in the residue coordinates and the rate. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {F K R C : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Field C]
variable {S : Subalgebra F K} {φ : K →+* R} {ι : K →+* C}
variable {a q r t x y : K} {s : ℚ} {n i j L : ℕ}
variable {α β : ℚ} {ψ : K →+* C}
variable {U : Type} [Field U] [CharZero U] {D : U →+ U} {σ : K →+* U}
variable {w z : K}

def second (s a b : K) :=
  2*(1+s)*(G a*G b)^2 - ((a+2)*G b+s*(b+2)*G a)

structure Target (s : ℚ) (a q r A Q T : C) : Prop where
  aq : Link (level s) a q A Q
  ar : Link (level s) a r A T
  qr : Link (level s) q r Q T
  same : source A Q T=source a q r
  point : output A Q T=0
  tangent : second (s:C) Q T=0

lemma map_source (φ : K →+* R) (a q r : K) :
    φ (source a q r)=source (φ a) (φ q) (φ r) := by simp [source]

lemma map_output (φ : K →+* R) (a q r : K) :
    φ (output a q r)=output (φ a) (φ q) (φ r) := by simp [output,G]

lemma map_second (φ : K →+* R) (s q r : K) :
    φ (second s q r)=second (φ s) (φ q) (φ r) := by simp [second,G,map_ofNat]

lemma fixed_source (f : Flow ℚ D) (e : D (σ a)=(-2*(1+s)) • σ a)
    (p : D (σ q)=σ q) (h : D (σ r)=s • σ r) :
    D (σ (source a q r))=0 := by
  rw [map_source,source,f.combine e (f.weight _ _
    (f.combine (show D (σ q)=(1:ℚ) • σ q by rwa [one_smul]) h) _)]
  rw [show -2*(1+s)+((2:ℕ):ℚ)*(1+s)=0 by push_cast;ring,zero_smul]

#print axioms map_source
#print axioms map_output
#print axioms map_second
#print axioms fixed_source
end
end SigmaSpin
