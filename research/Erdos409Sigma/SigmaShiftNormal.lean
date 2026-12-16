import SigmaShiftUnique

/-! Translate an arbitrary diagonal affine image of the four prime coordinates into a shift and a changed quadratic. -/

namespace SigmaShift
noncomputable section
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {q a r b : L}
local notation "ι" => algebraMap K L

open IntermediateField

def Free (K : Type*) [Field K] [Algebra K L] (q a : L) :=
  AlgebraicIndependent K (fun i : Bool => if i then q else a)

lemma Free.first (t : Free K q a) : Transcendental K q := by
  unfold Free at t
  exact t.transcendental true

lemma Free.next (t : Free K q a) : Transcendental (adjoin K {q}) a := by
  rw [IntermediateField.transcendental_adjoin_iff]
  unfold Free at t
  have j := t.transcendental_adjoin (s:={true}) (i:=false) (by decide)
  have w : (fun i : Bool => if i then q else a) '' {true} = {q} := Set.image_singleton
  rw [w] at j
  exact j

lemma Free.out (t : Free K q a) : a ∉ adjoin K {q} :=
  fun h => t.next (isAlgebraic_algebraMap (⟨a,h⟩ : adjoin K {q}))

lemma Free.nonzero (t : Free K q a) : phi q ≠ 0 := by
  intro h
  have g : X^2+X+1=(0:K[X]) := by
    apply transcendental_iff_injective.mp t.first
    simpa only [map_add,map_pow,map_zero,map_one,aeval_X,phi] using h
  have a := congrArg (Polynomial.eval (0:K)) g
  simp at a

def Equivalent (K : Type*) [Field K] [Algebra K L] (x y : L) :=
  ∃ c d : K,c ≠ 0 ∧ y=algebraMap K L c*x+algebraMap K L d

lemma normalize {q' a' r' b' : L}
    (e : base q' a' r' b') (x : Equivalent K q q') (y : Equivalent K a a')
    (t : Equivalent K r r') (w : Equivalent K b b') :
    ∃ m : Move K,m.Matches q a r b ∧ ∃ d : K,d ≠ 0 ∧ r'=ι d*(r+ι m.s) := by
  obtain ⟨c,u,_,g⟩ := x
  obtain ⟨d,v,dd,j⟩ := y
  obtain ⟨f,y,ff,k⟩ := t
  obtain ⟨l,z,ll,n⟩ := w
  let s := y/f
  let h := (v+1)/d-1
  let p := d/(l*f^2)
  let m : Move K := ⟨1/(l*f^2),s,h,z/l,p*c^2,p*(2*c*u+c-c^2),p*(u^2+u+1-c^2)⟩
  have f0 : ι f ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ff
  have d0 : ι d ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr dd
  have l0 : ι l ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ll
  have a₀ : a+1+ι h=(a'+1)/ι d := by
    simp only [j,h,map_sub,map_add,map_div₀,map_one]
    field_simp
    ring
  have r₀ : r'=ι f*(r+ι s) := by
    rw [k,show ι s=ι y/ι f from map_div₀ _ _ _]
    field_simp
  have b₀ : b+ι (z/l)=b'/ι l := by
    rw [n,map_div₀]
    field_simp
  have q₀ : m.quad q=ι p*phi q' := by
    simp only [g,Move.quad,m,phi,map_mul,map_add,map_sub,map_ofNat,map_one,map_pow]
    ring
  refine ⟨m,?_,f,ff,r₀⟩
  change (b+ι (z/l))*(r+ι s)^2+ι (1/(l*f^2))=(a+1+ι h)*m.quad q
  rw [b₀,a₀,q₀]
  unfold p
  simp only [map_div₀,map_mul,map_pow,map_one]
  unfold base at e
  rw [r₀] at e
  field_simp
  linear_combination e

#print axioms Free.first
#print axioms Free.next
#print axioms Free.out
#print axioms Free.nonzero
#print axioms normalize
end
end SigmaShift
