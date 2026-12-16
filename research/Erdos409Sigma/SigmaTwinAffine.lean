import SigmaTwinReduction

/-! A square-zero generator leaves only affine expressions after passage to the quotient. -/

namespace SigmaTwin
noncomputable section
open Finset
open scoped Classical
variable {I S : Type} [CommRing S] {A : Subring (I → ℚ)}

def Line (v x : S) := ∃ a b : ℤ,x=a+b*v

lemma Line.zero (v : S) : Line v 0 := ⟨0,0,by simp⟩
lemma Line.one (v : S) : Line v 1 := ⟨1,0,by simp⟩
lemma Line.self (v : S) : Line v v := ⟨0,1,by simp⟩

variable {x y v : S}

lemma Line.add (h : Line v x) (k : Line v y) : Line v (x+y) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨c,d,rfl⟩ := k
  exact ⟨a+c,b+d,by push_cast;ring⟩

lemma Line.neg (h : Line v x) : Line v (-x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨-a,-b,by push_cast;ring⟩

lemma Line.mul (sq : v^2=0) (h : Line v x) (k : Line v y) : Line v (x*y) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨c,d,rfl⟩ := k
  refine ⟨a*c,a*d+b*c,?_⟩
  push_cast
  linear_combination b*d*sq

lemma generate {G : Set (I → ℚ)} (f : Subring.closure G →+* S) (sq : v^2 = 0)
    (h : ∀ z : Subring.closure G,z.val ∈ G → Line v (f z)) (z : Subring.closure G) :
    Line v (f z) := by
  rcases z with ⟨t,e⟩
  induction e using Subring.closure_induction with
  | mem x hx => exact h _ hx
  | zero => change Line v (f 0); rw [map_zero]; exact .zero v
  | one => change Line v (f 1); rw [map_one]; exact .one v
  | add x y hx hy a b =>
    change Line v (f (⟨x,hx⟩+⟨y,hy⟩))
    rw [map_add]
    exact a.add b
  | neg x hx a =>
    change Line v (f (-⟨x,hx⟩))
    rw [map_neg]
    exact a.neg
  | mul x y hx hy a b =>
    change Line v (f (⟨x,hx⟩*⟨y,hy⟩))
    rw [map_mul]
    exact .mul sq a b

#print axioms Line.add
#print axioms Line.neg
#print axioms Line.mul
#print axioms generate
end
end SigmaTwin
