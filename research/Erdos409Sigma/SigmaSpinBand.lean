import SigmaSpinTransport

/-! Exclude any simultaneous target on an ultrafilter of balanced samples. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open scoped Classical
variable {u : Ultrafilter ℕ} {s : ℚ} {L : ℕ}
variable {a q r x y z : ℕ → ℂ}
variable {p m n : ℕ → ℕ} {A Q T : World u}

def Room (s : ℚ) (p q r : ℕ) :=
  ∃ S : ℝ, 4< S ∧ threshold (s:ℂ)< S ∧
    Band S (level s) p ∧ Band S (level s) q ∧ Band S (level s) r ∧
    p≠q ∧ p≠r ∧ q≠r

def whole (u : Ultrafilter ℕ) (p : ℕ → ℕ) := pack u (fun i => (p i:ℂ))

theorem impossible (h : ∀ᶠ i in u,Room s (p i) (m i) (n i))
    (e : s≠0) (l : 1+s≠0)
    (t : Target s (whole u p) (whole u m) (whole u n) A Q T) : False := by
  obtain ⟨x,rfl⟩ := mk_surjective A
  obtain ⟨y,rfl⟩ := mk_surjective Q
  obtain ⟨z,rfl⟩ := mk_surjective T
  obtain ⟨i,⟨S,g,w,k,b,c,f,o,v⟩,⟨a₁,a₂,a₃,r,d,j⟩⟩ :=
    (h.and (send (x:=x) (y:=y) (z:=z) t)).exists
  have m₀ : (s:ℂ)≠0 := by exact_mod_cast e
  have n₀ : 1+(s:ℂ)≠0 := by exact_mod_cast l
  exact exclude g (paces e l).1 w m₀ n₀ k b c f o v a₁ a₂ a₃ r
    (sub_eq_zero.mp d) (sub_eq_zero.mp j)

#print axioms impossible
end
end SigmaSpin
