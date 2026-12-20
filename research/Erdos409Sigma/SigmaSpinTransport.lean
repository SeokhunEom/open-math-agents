import SigmaSpinClosure

/-! Export a finite system of equations from the complex ultrapower to the samples. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open scoped Classical
variable {u : Ultrafilter ℕ} {s : ℚ} {L : ℕ}
variable {a q r x y z : ℕ → ℂ}

def pack (u : Ultrafilter ℕ) : (ℕ → ℂ) →+* World u := Ultrafield.mk

lemma eq_pack : pack u x=pack u y ↔ ∀ᶠ i in u,x i=y i := mk_eq_mk
lemma zero_pack : pack u x=0 ↔ ∀ᶠ i in u,x i=0 := mk_eq_zero

lemma rational (u : Ultrafilter ℕ) (s : ℚ) :
    pack u (fun _ => (s:ℂ))=(s:World u) := by
  exact map_ratCast ((pack u).comp (Pi.constRingHom ℕ ℂ)) s

lemma send_link (h : Link L (pack u a) (pack u q) (pack u x) (pack u y)) :
    ∀ᶠ k in u,Link L (a k) (q k) (x k) (y k) := by
  obtain ⟨i,j,hi,hj,bi,bj,d⟩ := h
  simp only [←map_pow,←map_mul,eq_pack] at d
  rcases d with d|d
  · exact d.mono fun k hk => ⟨i,j,hi,hj,bi,bj,.inl hk⟩
  exact d.mono fun k hk => ⟨i,j,hi,hj,bi,bj,.inr hk⟩

lemma send (h : Target s (pack u a) (pack u q) (pack u r) (pack u x) (pack u y) (pack u z)) :
    ∀ᶠ k in u,Target s (a k) (q k) (r k) (x k) (y k) (z k) := by
  obtain ⟨f,g,b,e,p,t⟩ := h
  rw [←map_source,←map_source,eq_pack] at e
  rw [←map_output,zero_pack] at p
  rw [←rational,←map_second,zero_pack] at t
  filter_upwards [send_link f,send_link g,send_link b,e,p,t] with i m n o j l w
  exact ⟨m,n,o,j,l,w⟩

#print axioms rational
#print axioms send_link
#print axioms send
end
end SigmaSpin
