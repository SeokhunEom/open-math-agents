import SigmaOrbitLowest

/-! An operator with strictly negative weight acts locally nilpotently on a stable finite-dimensional space. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable {E : Derivation F K K}

lemma slope (t : ∀ x,D (E x)=E (D x)+p • E x) (h : x∈part D q) :
    E x∈part D (q+p) := by
  have move (n : ℕ) : (shift D (q+p)^n) (E x)=E ((shift D q^n) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,apply_shift,t,pow_succ' (shift D q),
        Module.End.mul_apply,apply_shift,map_sub,E.map_smul,add_smul]
      abel
  obtain ⟨n,b⟩ := (mem_maxGenEigenspace _ _ _).mp h
  exact (mem_maxGenEigenspace _ _ _).mpr ⟨n,(move n).trans ((congrArg E b).trans E.map_zero)⟩

lemma descend (t : ∀ x,D (E x)=E (D x)+p • E x) {l : ℚ} (h : x∈lower D o l) :
    E x∈lower D o (l+o p) := by
  refine lower_induct (motive := fun z => E z∈lower D o (l+o p)) h ?_ (by simp) ?_
  · intro q b y i
    exact lower_mem (slope t i) (by rw [map_add]; linarith)
  intro y z i j
  rw [map_add]
  exact Submodule.add_mem _ i j

lemma start (h : x∈pool D) (o : F →+ ℚ) : ∃ l : ℚ, x∈lower D o l := by
  refine Submodule.iSup_induction (motive := fun y => ∃ l,y∈lower D o l) _ h
    (fun p _ i => ⟨o p+1,lower_mem i (by linarith)⟩) ⟨0,by simp⟩ ?_
  rintro y z ⟨l,u⟩ ⟨k,v⟩
  exact ⟨max l k,Submodule.add_mem _ (lower_move u (le_max_left _ _))
    (lower_move v (le_max_right _ _))⟩

theorem stop [IsAlgClosed F] [FiniteDimensional F W]
    (c : ∀ z∈W,D z∈W) (f : ∀ z∈W,E z∈W) (lx : x∈W)
    (b : Floor D W o s) (h : o p < 0) (t : ∀ x,D (E x)=E (D x)+p • E x) :
    ∃ n : ℕ,E^[n] x=0 := by
  obtain ⟨l,u⟩ := start (contains c lx) o
  obtain ⟨n,i⟩ := exists_nat_gt ((l-o s)/(-o p))
  rw [div_lt_iff₀ (by linarith : 0 < -o p)] at i
  have j (m : ℕ) : E^[m] x ∈ W ∧ E^[m] x ∈ lower D o (l+m*o p) := by
    induction m with
    | zero => simpa using And.intro lx u
    | succ m ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact ⟨f _ ih.1,descend t ih.2⟩
  exact ⟨n,b.vanish c (j n).1 (lower_move (j n).2 (by linarith))⟩

#print axioms slope
#print axioms descend
#print axioms start
#print axioms stop
end
end SigmaOrbit
