import SigmaTwinFrobenius

/-! Even rational entries of a finite vector give a nilpotent in every reduction modulo two. -/

namespace SigmaTwin
noncomputable section
open Finset
open scoped Classical
variable {I S : Type} [CommRing S] {A : Subring (I → ℚ)}

def Small (x : ℚ) := ∃ a b : ℤ, Odd b ∧ (b:ℚ)*x=2*a
def UnitAt (x : ℚ) := ∃ a b : ℤ, Odd a ∧ Odd b ∧ (b:ℚ)*x=a

lemma cast_odd (e : (2:S)=0) {n : ℤ} (p : Odd n) : (n:S)=1 := by
  obtain ⟨z,rfl⟩ := p
  push_cast
  rw [e,zero_mul,zero_add]

lemma at_one {t : A} {m : ℚ} (f : A →+* S) (e : (2:S)=0)
    (h : ∀ i,t.val i=m) (u : UnitAt m) : f t = 1 := by
  obtain ⟨a,b,p,q,k⟩ := u
  have r : (b:A)*t=a := by
    ext i
    change ((b:A).val i)*t.val i=(a:A).val i
    simp only [Subring.coe_intCast,Pi.intCast_apply,h,k]
  have v := congrArg f r
  rwa [map_mul,map_intCast,map_intCast,cast_odd e q,cast_odd e p,one_mul] at v

lemma nil [Fintype I] {t : A} (f : A →+* S) (e : (2:S)=0)
    (h : ∀ i,Small (t.val i)) : IsNilpotent (f t) := by
  unfold Small at h
  choose a b o eq using h
  have z : ∏ i : I, ((b i:A)*t-2*(a i:A)) = 0 := by
    apply (show Function.Injective A.subtype from fun _ _ => Subtype.ext)
    rw [map_prod,map_zero]
    funext i
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (mem_univ i)
    simp only [map_sub,map_mul,map_intCast,map_ofNat,Pi.sub_apply,Pi.mul_apply,Pi.intCast_apply,
      Pi.ofNat_apply,Subring.subtype_apply,eq i,sub_self]
  have k := congrArg f z
  simp only [map_prod,map_zero,map_sub,map_mul,map_ofNat,map_intCast,e,zero_mul,sub_zero,
    cast_odd e (o _),one_mul,prod_const,card_univ] at k
  exact ⟨_,k⟩

#print axioms cast_odd
#print axioms at_one
#print axioms nil
end
end SigmaTwin
