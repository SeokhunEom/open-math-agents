import SigmaCragAll

/-! Bound the number of extra generators needed to rule out a profitable
extension of any prescribed length, allowing consecutive free adjunctions. -/

namespace SigmaMooring
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaSequence (desk Fuel)
open SigmaReef (Credit Full)
open SigmaLookup (rate_top)
open SigmaOrchid (End)
open IntermediateField
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {E F G : IntermediateField ℚ (U u)} {S : Set (U u)}
variable {n k D j : ℕ} {B ε s t : ℝ} {z : U u}

inductive Path (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) :
    ℕ → ℝ → IntermediateField ℚ (U u) → Prop
  | nil : Path l E 0 0 E
  | add {n : ℕ} {s : ℝ} {F : IntermediateField ℚ (U u)} {z : U u} {t : ℝ} : Path l E n s F → Credit l F z t →
      Path l E (n+1) (s+t) (F.adjoinSet {z})

lemma Path.append (p : Path l E n s F) (q : Path l F k t G) :
    Path l E (n+k) (s+t) G := by
  induction q with
  | nil => simpa only [add_zero] using p
  | add _ b ih =>
    rw [←Nat.add_assoc,←add_assoc]
    exact ih.add b

lemma desk_cast (S : Set (U u)) (f : Fin n → U u) (z : U u) (i : Fin n) :
    desk S (Fin.snoc f z) i.castSucc=desk S f i := by
  have w : Fin.snoc f z '' Set.Iio i.castSucc=f '' Set.Iio i := by
    ext x
    constructor
    · rintro ⟨j,h,rfl⟩
      cases j using Fin.lastCases with
      | last => exact ((Fin.le_last _).not_gt h).elim
      | cast j => exact ⟨j,Fin.castSucc_lt_castSucc_iff.mp h,by rw [Fin.snoc_castSucc]⟩
    rintro ⟨j,h,rfl⟩
    exact ⟨j.castSucc,Fin.castSucc_lt_castSucc_iff.mpr h,Fin.snoc_castSucc ..⟩
  rw [desk,w,desk]

lemma desk_last (S : Set (U u)) (f : Fin n → U u) (z : U u) :
    desk S (Fin.snoc f z) (Fin.last n)=adjoin ℚ (S ∪ Set.range f) := by
  have w : Fin.snoc f z '' Set.Iio (Fin.last n)=Set.range f := by
    ext x
    constructor
    · rintro ⟨j,h,rfl⟩
      cases j using Fin.lastCases with
      | last => exact ((lt_irrefl (Fin.last n)) h).elim
      | cast j => exact ⟨j,by rw [Fin.snoc_castSucc]⟩
    rintro ⟨j,rfl⟩
    exact ⟨j.castSucc,Fin.castSucc_lt_last j,Fin.snoc_castSucc ..⟩
  rw [desk,w]

lemma Path.trace (p : Path l (adjoin ℚ S) n s F) :
    ∃ (f : Fin n → U u) (v : Fin n → ℝ),
      (∀ i,Credit l (desk S f i) (f i) (v i)) ∧ s=∑ i,v i ∧
      F=adjoin ℚ (S ∪ Set.range f) := by
  induction p with
  | nil => exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,by simp,by simp⟩
  | @add n s F z t _ c ih =>
    obtain ⟨f,v,r,rfl,rfl⟩ := ih
    refine ⟨Fin.snoc f z,Fin.snoc v t,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rwa [desk_last,Fin.snoc_last,Fin.snoc_last]
      | cast i => rw [desk_cast,Fin.snoc_castSucc,Fin.snoc_castSucc];exact r i
    · simp only [Fin.sum_univ_castSucc (f:=Fin.snoc v t),Fin.snoc_last,Fin.snoc_castSucc]
    rw [adjoinSet_eq,←adjoin_union,Fin.range_snoc,Set.union_assoc,Set.union_singleton]

def Available (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) (B : ℝ) :=
  ∀ ⦃n s F⦄,Path l E n s F → s≤ B

lemma available (g : Fuel l S B) : Available l (adjoin ℚ S) B := by
  intro n s F p
  obtain ⟨f,v,t,rfl,_⟩ := p.trace
  exact (SigmaMyrtle.sum_credit g t).2 univ

lemma Available.after (b : Available l E B) (p : Path l E n s F) :
    Available l F (B-s) := by
  intro k t G q
  linarith only [b (p.append q)]

/-- No extension using at most D adjunctions can earn the indicated amount. -/
def Safe (l : Tendsto M u atTop) (ε : ℝ) (D : ℕ) (E : IntermediateField ℚ (U u)) :=
  ∀ ⦃n s F⦄,Path l E n s F → n≤ D → s< ε

lemma Available.reserve (b : Available l E B) (D n : ℕ) (t : B<n*ε) :
    ∃ k≤ n*D,∃ s F,Path l E k s F ∧ Safe l ε D F := by
  induction n generalizing E B with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at t
    exact (t.not_ge (b Path.nil)).elim
  | succ n ih =>
    by_cases h : Safe l ε D E
    · exact ⟨0,Nat.zero_le _,0,E,Path.nil,h⟩
    unfold Safe at h
    push Not at h
    obtain ⟨k,s,F,p,g,j⟩ := h
    rw [Nat.cast_succ,add_mul,one_mul] at t
    obtain ⟨m,w,t,G,q,r⟩ := ih (b.after p) (by linarith only [t,j])
    exact ⟨k+m,by rw [Nat.succ_mul];omega,s+t,G,p.append q,r⟩

lemma Path.finite (p : Path l (adjoin ℚ S) n s F) :
    ∃ T : Finset (U u),T.card≤ n ∧ (∀ z∈T,z∈small (rate_top l)) ∧
      F=adjoin ℚ (S ∪ (T : Set (U u))) := by
  obtain ⟨f,v,t,_,rfl⟩ := p.trace
  refine ⟨univ.image f,card_image_le.trans (by simp),?_,by rw [coe_image,coe_univ,Set.image_univ]⟩
  intro z h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (t i).1

theorem stop (g : Fuel l S B) (D n : ℕ) (t : B<n*ε) :
    ∃ T : Finset (U u),T.card≤ n*D ∧ (∀ z∈T,z∈small (rate_top l)) ∧
      Safe l ε D (adjoin ℚ (S ∪ (T : Set (U u)))) := by
  obtain ⟨k,h,s,F,p,b⟩ := (available g).reserve D n t
  obtain ⟨T,c,r,rfl⟩ := p.finite
  exact ⟨T,c.trans h,r,b⟩

lemma Safe.reduce (b : Safe l ε D E) (g : n≤ D) : Safe l ε n E :=
  fun _ _ _ q h => b q (h.trans g)

lemma Safe.step (b : Safe l ε (D+1) E) (h : Credit l E z 0) :
    Safe l ε D (E.adjoinSet {z}) := by
  intro n s F p v
  have q := b ((Path.nil.add h).append p) (by omega)
  simpa only [zero_add] using q

lemma Safe.include_of (b : Safe l ε (D+1) E) (h : z∉E.acl → Credit l E z 0) :
    ∃ F : IntermediateField ℚ (U u),E≤ F ∧ z∈F.acl ∧ Safe l ε D F := by
  by_cases c : z∈E.acl
  · exact ⟨E,le_rfl,c,b.reduce (by omega)⟩
  exact ⟨_,le_adjoinSet E {z},SigmaQuota.enters E z,b.step (h c)⟩

lemma Safe.no_full (b : Safe l ε D E) (e : ε≤1) (g : 1≤ D) : ¬ Full l E := by
  rintro ⟨z,p⟩
  have w := b (Path.nil.add p) g
  linarith only [w,e]

lemma Safe.end_of (b : Safe l ε D E) (e : ε≤1) (g : 2≤ D) : End l ε E := by
  rintro ⟨z,t,h⟩
  have c := b (Path.nil.add h.pay) (by omega)
  obtain ⟨x,d⟩ := h.pair (by simpa only [zero_add] using c)
  have p := b ((Path.nil.add h.pay).add d) g
  linarith only [p,e,h.pay.2.2.1]

/-- Without a cardinality bound one finite extension works for every
depth simultaneously. -/
theorem stop_all (g : Fuel l S B) (e : 0<ε) :
    ∃ T : Finset (U u),(∀ z∈T,z∈small (rate_top l)) ∧
      ∀ D : ℕ,Safe l ε D (adjoin ℚ (S ∪ (T : Set (U u)))) := by
  let R : Set ℝ := {s | ∃ n F,Path l (adjoin ℚ S) n s F}
  have nz : R.Nonempty := ⟨0,0,_,Path.nil⟩
  have bd : BddAbove R := by
    refine ⟨B,?_⟩
    rintro s ⟨_,_,p⟩
    exact available g p
  obtain ⟨s,⟨n,F,p⟩,v⟩ := exists_lt_of_lt_csSup nz (sub_lt_self (sSup R) e)
  obtain ⟨T,_,h,rfl⟩ := p.finite
  refine ⟨T,h,?_⟩
  intro D k t G q _
  have a := le_csSup bd (show s+t∈R from ⟨n+k,G,p.append q⟩)
  linarith only [a,v]

#print axioms Path.append
#print axioms desk_cast
#print axioms desk_last
#print axioms Path.trace
#print axioms available
#print axioms Available.after
#print axioms Available.reserve
#print axioms Path.finite
#print axioms stop
#print axioms Safe.reduce
#print axioms Safe.step
#print axioms Safe.include_of
#print axioms Safe.no_full
#print axioms Safe.end_of
#print axioms stop_all

end
end SigmaMooring
