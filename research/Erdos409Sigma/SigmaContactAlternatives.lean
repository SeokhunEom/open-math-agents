import SigmaContactFixed

/-! A common bound for preserved and moving principal residue ideals. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

lemma fixed_root (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (m : φ (output a q r)=0)
    (g : ∀ z, φ z=0 → φ (D z)=0) (u : φ q≠0 ∨ φ r≠0) :
    Resonance D s 6 := by
  rcases u with u|u
  · exact fixed f e p h m g (i:=(0,1,0)) (by simp [terms]) (by simpa [powers] using u)
  exact fixed f e p h m g (i:=(0,0,1)) (by simp [terms]) (by simpa [powers] using u)

lemma Resonance.mono {m n : ℕ} (g : Resonance D s m) (h : m≤ n) : Resonance D s n := by
  obtain ⟨a,b,p,q,u,v⟩ := g
  exact ⟨a,b,p.trans h,q.trans h,u,v⟩

theorem alternatives [CharZero F] [CharZero R] [IsDomain K]
    (f : Flow F D) (hs : 1+s≠0) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (u : q≠0) (w : r≠0)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (m : φ (output a q r)=0) (z : φ (D (output a q r))=0)
    (g : ∀ x, φ x=0 → t∣x) (v : φ t=0) (b : φ q≠0 ∨ φ r≠0)
    (o : ShortOrder φ t 217 (box F a q r 72)) :
    Resonance D s 216 := by
  by_cases j : φ (D t)=0
  · refine (fixed_root f e p h m ?_ b).mono (by decide)
    intro x hx
    obtain ⟨c,rfl⟩ := g _ hx
    rw [f.prod,map_add,map_mul,map_mul,j,v,zero_mul,zero_mul,add_zero]
  exact resonance f e p h l u w (dependence f hs e p h m z o v j)

#print axioms fixed_root
#print axioms Resonance.mono
#print axioms alternatives
end
end SigmaContact
