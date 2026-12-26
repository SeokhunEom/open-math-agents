import SigmaCliffAll

/-! A polynomial relation with table coefficients survives a suitable section
of the scale projection. This keeps the full constant field in the obstruction. -/

namespace SigmaTarn
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaLookup (rate rate_top)
open SigmaDune (base)
open SigmaWalnut (Stock)
open SigmaChestnut (level)
open Polynomial
open SigmaTables (constantField constants plain)
open SigmaCoast (Cross)
open SigmaBeach (PolynomialRange)
variable {u v : Ultrafilter ℕ} {V H K p m x q M π : ℕ → ℕ}
variable {l : Tendsto V u atTop} {L : Tendsto M v atTop} {ρ δ : ℝ}

lemma retain {X : ℕ → ℕ} {f : Polynomial (constantField L)}
    (g : aeval (N v q) f=N v X) (l : Tendsto V u atTop) :
    ∃ A : ℕ → ℕ → Prop,(∀ n,∀ᶠ i in v,A n i) ∧
      ∀ r : ℕ → ℕ,(∀ᶠ i in u,M (r i)=V i) → (∀ n,∀ᶠ i in u,A n (r i)) →
        N u (X ∘ r)∈base l (q ∘ r) := by
  let S := range (f.natDegree+1)
  let y := fun j => (f.coeff j).val.rep
  have b (j : ℕ) : (f.coeff j).val∈constants L := (f.coeff j).property
  choose C d using fun j => mem_bddHeight.mp (SigmaTables.mem_constants.mp (b j)).1
  choose T size z using fun j n =>
    SigmaLookup.mem_lookup.mp (SigmaTables.mem_constants.mp (b j)).2 n
  have sum : liftQ v (∑ j∈S,y j*(fun i => (q i:ℚ))^j)=N v X := by
    rw [←g,aeval_eq_sum_range' (Nat.lt_succ_self _),map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,map_pow,Algebra.smul_def]
    exact congrArg (fun t => t*(N v q)^j) (mk_rep _)
  let A (n i : ℕ) := (∑ j∈S,y j i*(q i:ℚ)^j)=(X i:ℚ) ∧
    ∀ j∈S,height (y j i)≤C j*rate M i ∧ y j i∈T j n (M i) ()
  refine ⟨A,fun n => ?_,?_⟩
  · have w : ∀ᶠ i in v,∀ j∈S,height (y j i)≤C j*rate M i ∧ y j i∈T j n (M i) () :=
      (eventually_all_finset S).mpr fun j _ => (d j).and (z j n)
    filter_upwards [mk_eq_mk.mp sum,w] with i e h
    exact ⟨by simpa only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply] using e,h⟩
  intro r k w
  have a (j : ℕ) (m : j∈S) : liftQ u (y j ∘ r)∈constants l := by
    refine SigmaTables.mem_constants.mpr ⟨mk_mem_bddHeight.mpr ⟨C j,?_⟩,SigmaLookup.read_mk.mpr ?_⟩
    · filter_upwards [k,w 0] with i e t
      simpa only [rate,e,Function.comp_apply] using (t.2 j m).1
    intro n
    refine ⟨T j n,size j n,?_⟩
    filter_upwards [k,w n] with i e t
    simpa only [plain,e,Function.comp_apply] using (t.2 j m).2
  have eq : liftQ u (∑ j∈S,(y j ∘ r)*(fun i => (q (r i):ℚ))^j)=N u (X ∘ r) := by
    apply mk_eq_mk.mpr
    filter_upwards [w 0] with i h
    simpa only [Finset.sum_apply,Pi.mul_apply,Function.comp_apply,Pi.pow_apply] using h.1
  rw [←eq,map_sum]
  apply sum_mem
  intro j m
  rw [map_mul,map_pow]
  exact mul_mem (SigmaQuota.lower (constantField l) (N u (q ∘ r)) (a j m))
    (pow_mem (SigmaQuota.enters (constantField l) (N u (q ∘ r))) _)

lemma bounds (s : Sample u x V H K p) (e : Cross u v V M π m) :
    ∀ᶠ i in v,0< x (p (π i)+m i) ∧ x (p (π i)+m i)≤ M i^7 := by
  obtain ⟨k,n,b⟩ := s.scale
  have d : Dash v (H ∘ π) m := by
    intro j
    filter_upwards [e.tiny (j*k)] with i h
    rw [pow_mul,←congrFun e.equal i,Function.comp_apply,b] at h
    exact (Nat.pow_le_pow_iff_left n.ne').mp h
  filter_upwards [e.top.eventually s.run,SigmaGaps.shorter (s.long.comp e.top) d] with i y f
  rw [←congrFun e.equal i]
  exact ⟨lt_trans zero_lt_one (s.chain.gt _),(y _ f).2⟩

theorem projected (pr : PolynomialRange ρ) (u₀ : ρ≤2) (s : Sample u x V H K p)
    (e : Cross u v V M π m) {L : Tendsto M v atTop}
    (h : ∀ᶠ i in v,M i≤ q i ∧ q i< M i^6) (c : level M (N v q)<ρ) :
    N v (fun i => x (p (π i)+m i))∉base L q := by
  intro g
  have st : Stock L q := ⟨h.mono fun _ i => i.1,h.mono fun _ i => i.2,
    SigmaGale.broad_label (SigmaCoast.Cross.wide s e) (SigmaGale.readable g)⟩
  obtain ⟨f,w⟩ := pr st c g (bounds s e)
  obtain ⟨A,a,b⟩ := retain w s.top
  obtain ⟨δ,t,d⟩ := exists_between c
  have z := SigmaCape.price L (SigmaDouble.nat_small (a:=q) (k:=6) L (h.mono fun _ i => i.2.le))
    (h.mono fun _ i => i.1)
  let B (n i : ℕ) := A n i ∧ SigmaBeach.Test M m q δ n i
  have test (n : ℕ) : ∀ᶠ i in v,B n i := by
    filter_upwards [a n,e.tiny n,h,SigmaSkerry.below z t] with i y k j r
    exact ⟨y,k,j.1,j.2,r⟩
  obtain ⟨r,k,j⟩ := SigmaMyrtle.section_of (π:=π) (M:=V) (A:=B) (s.top.comp e.top) test
  rw [SigmaDahlia.project e.top] at k j
  have eq : ∀ᶠ i in u,M (r i)=V i := k.mono fun i y =>
    (congrFun e.equal (r i)).symm.trans (congrArg V y)
  have y (n : ℕ) : ∀ᶠ i in u,SigmaBeach.Test V (m ∘ r) (q ∘ r) δ n i := by
    filter_upwards [eq,j n] with i v₀ h₀
    simpa only [SigmaBeach.Test,rate,v₀,Function.comp_apply] using h₀.2
  refine SigmaBeach.independent pr u₀ s (m:=m ∘ r) (q:=q ∘ r) (fun n => (y n).mono fun _ i => i.1)
    ((y 0).mono fun _ i => ⟨i.2.1,i.2.2.1⟩) ((SigmaBeach.read s.top
      ((y 0).mono fun _ i => i.2)).trans_lt d) ?_
  have e₀ : N u ((fun i => x (p (π i)+m i)) ∘ r) = N u (fun i => x (p i+(m ∘ r) i)) :=
    N_eq (k.mono fun i y => by simp only [Function.comp_apply,y])
  rw [←e₀]
  exact b r eq (fun n => (j n).mono fun _ i => i.1)

#print axioms retain
#print axioms bounds
#print axioms projected

end
end SigmaTarn

