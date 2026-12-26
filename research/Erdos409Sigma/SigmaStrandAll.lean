import SigmaFrithAll

/-! A joint bound on logarithmic derivative gains over finitely many algebraic functions.
Each place chooses its own function. All functions share the same base argument,
shift, and finite set of constants when the estimates are combined. -/

namespace SigmaStrand
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (base)
open SigmaGale (Charts Model pair rates Benefit modAt gap cheap equation positive
  Samples Choice axisAt maps single shared named bill project representative price)
open SigmaWalnut (Stock Direction toll length_large copy_bound)
open SigmaDouble (closureOf)
variable {u v : Ultrafilter ℕ} {V a m w M : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {k : ℕ}
variable {X B R W : U u} {Y Z : J → U u} {ε : ℝ}
variable {r : ℕ → ℕ} {P : Derivation ℚ (U u) (U u)}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v}

def PaysMany (x y : J → ℚ) (B : ℝ) :=
  ∃ p : Place ℚ → ℝ,∃ C : ℝ,B≤ C ∧ HasMean p C ∧
    ∀ v,0< p v → ∃ j,p v≤ SigmaExcess.income (x j) (y j/x j) v

def entries (Y : J → U u) (W : U u) (j : J × Bool) := pair (Y j.1) W j.2

def slopes (X B W : U u) (Y Z : J → U u) (j : J × Bool) :=
  rates X B W (Y j.1) (Z j.1) j.2

lemma profitable [Finite J] [Nonempty J] (pa : ∀ᶠ i in u,0< a i)
    (pm : ∀ᶠ i in u,0< M i) (pw : ∀ᶠ i in u,0< w i)
    (nx : ∀ j,Y j≠0) (ny : ∀ j,Z j≠0)
    (h : ∀ᶠ i in u,PaysMany (fun j => (Y j).rep i) (fun j => M i*(Z j).rep i)
      (ε*rate V i+log (w i:ℝ))) :
    Benefit V (entries Y (N u w)) (slopes (N u a) (N u M) (N u w) Y Z) ε := by
  filter_upwards [pa,pm,pw,eventually_all.mpr (fun j => away (nx j)),
    eventually_all.mpr (fun j => away (ny j)),h,
    eventually_all.mpr (fun j => representative a M w (Y j) (Z j))]
    with i p m t n d s r
  obtain ⟨g,C,e,c,j⟩ := s
  have z := (c.add (hasMean_log (a i/(M i:ℚ)))).sub (hasMean_arch (log (w i:ℝ)))
  rw [add_zero] at z
  refine ⟨_,le_sub_iff_add_le.mpr e,_,z,?_⟩
  intro v
  have pick : ∃ j : J,0< g v → g v≤ SigmaExcess.income ((Y j).rep i)
      (M i*(Z j).rep i/(Y j).rep i) v := by
    by_cases b : 0< g v
    · obtain ⟨k,o⟩ := j v b
      exact ⟨k,fun _ => o⟩
    exact ⟨Classical.arbitrary _,fun l => (b l).elim⟩
  obtain ⟨k,o⟩ := pick
  obtain ⟨b,y⟩ := price p m t (n k) (d k) o
  refine ⟨(k,b),?_⟩
  simp only [entries,slopes,(r k b).1,(r k b).2]
  exact y

theorem limit [Finite J] [Nonempty J] [Fintype A] [Fintype I] [LinearOrder I] {L : ℕ → ℕ} {C : ℝ}
    (l : Tendsto L v atTop) (h : Model T X P φ z x D) (a : ∀ j,Charts T X (Y j) B R W P)
    (b : ∀ j,φ j B∈Hull z) (r : ∀ j,φ j R∈Hull z)
    (sm : ∀ j,Sum.elim z x j∈small (rate_top l))
    (cost : ∀ᶠ n in v,(∑ j,SigmaUltralog.cost ((z j).rep n))≤ C*rate L n)
    (j : C+1≤ Fintype.card I * ε)
    (f : ∀ i,Benefit L (φ i ∘ entries Y W) (φ i ∘ slopes X B W Y (P ∘ Y)) ε) : False := by
  have g := SigmaIncline.estimate (f:=fun i => φ i ∘ entries Y W)
    (g:=fun i => φ i ∘ slopes X B W Y (P ∘ Y)) (rate_top l) h.coord sm
    (fun i t => h.menu (a t.1) b r i t.2)
    (fun i t => (map_ne_zero_iff _ (φ i).injective).mpr ((a t.1).nonzero t.2).1)
    (fun i t => (map_ne_zero_iff (φ i) (φ i).injective).mpr ((a t.1).nonzero t.2).2)
    (fun i j k t => h.along (a t.1) b r i j k t.2) (show (0:ℝ)<1/2 by norm_num)
  have t := rate_top l
  obtain ⟨n,e,v₁,o,d,w⟩ := (cost.and ((eventually_all.mpr f).and (g.and
    ((t.eventually (eventually_ge_atTop 0)).and (t.eventually (eventually_gt_atTop (2*charge ℚ ℚ))))))).exists
  choose f₀ m p using v₁
  have y := sum_le_sum (s:=univ) fun i _ => m i
  rw [sum_const,card_univ,nsmul_eq_mul] at y
  linarith only [o f₀ p,e,w,y,mul_le_mul_of_nonneg_right j d]

theorem amplify [Finite J] [Nonempty J] (b : Stock l a) (h : T.Finite) (inc : T⊆constants l)
    (e : SigmaGale.Cheap m) (p : ∀ i,r i≤ m (V i)) (s : ∀ᶠ n in atTop,m n≤ n^6)
    (f : ∀ j,Charts T (N u a) (Y j) (N u (m ∘ V)) (N u r) W P) (d : 0<ε)
    (z : Benefit V (entries Y W) (slopes (N u a) (N u (m ∘ V)) W Y (P ∘ Y)) ε) : False := by
  obtain ⟨v,t,o⟩ := SigmaWalnut.pick b h inc e p
  have w : ∀ x∈shared T V m r,x∈small (rate_top l) := by
    rintro _ (rfl|rfl|k)
    · exact SigmaDouble.nat_small (a:=m ∘ V) (k:=6) l (l.eventually s)
    · exact SigmaDouble.nat_small (a:=r) (k:=6) l ((l.eventually s).mono fun i t => (p i).trans t)
    exact (SigmaTables.mem_constants.mp (inc k)).1
  obtain ⟨A,a₀,s,ai,sm,y⟩ := named o l ((h.insert _).insert _) w
  obtain ⟨C,c⟩ := bill (o.top l) sm ai.ne_zero
  obtain ⟨k,bk⟩ := exists_nat_gt ((C+1)/ε)
  obtain ⟨g,v₀⟩ := o.independent ai k
  obtain ⟨D,co⟩ := coordinates v₀
  have j : C+1 ≤ (Fintype.card (Fin k):ℝ)*ε := by
    rw [Fintype.card_fin]
    exact ((div_lt_iff₀ d).mp bk).le
  have m₀ : Model T (N u a) P (maps o g) (SigmaUltralog.Z v s) (axisAt a v g) D :=
    ⟨co,fun i => pull_at (o.projects (g i)) a,
      fun i _ d => y (g i) _ (Or.inr (Or.inr d)),(f (Classical.arbitrary J)).fix,(f (Classical.arbitrary J)).axis⟩
  refine limit (o.top l) m₀ f (fun i => y (g i) _ (Or.inl rfl))
    (fun i => y (g i) _ (Or.inr (Or.inl rfl))) ?_ c j (fun i => project o z (g i))
  rintro (i|i)
  · exact sm i
  exact copy_bound o l b g i

lemma parameters [Finite J] (y : ∀ j,Y j∈base l a) :
    ∃ T : Set (U u),T.Finite ∧ T⊆constants l ∧
      ∀ j,Y j∈closureOf (insert (N u a) T) := by
  choose A f inc m using fun j => SigmaGale.finite (y j)
  refine ⟨⋃ j,A j,Set.finite_iUnion f,Set.iUnion_subset inc,fun j => ?_⟩
  have w : insert (N u a) (A j) ⊆ insert (N u a) (⋃ j,A j) :=
    Set.insert_subset_insert (Set.subset_iUnion A j)
  exact acl_mono (adjoin.mono ℚ _ _ w) (m j)

theorem barrier_of_nonempty [Finite J] [Nonempty J] (h : Direction l a P)
    (y : ∀ j,Y j∈base l a) (d : ∀ j,P (Y j)≠0) (v : 0<ε)
    (e : 1≤((k:ℝ)+1)*ε) (b : ℕ) :
    ∀ᶠ i in u,¬PaysMany (fun j => (Y j).rep i)
      (fun j => modAt k b (V i)*(P (Y j)).rep i) (toll V a i+3*(ε*rate V i)) := by
  by_contra z
  obtain ⟨T,n,t,c⟩ := parameters y
  let m := modAt k b ∘ V
  let r := fun i => gap (m i) (a i)
  let w := fun i => SigmaGale.next (m i) (a i)
  have p (i) : 0< m i := positive ..
  have s (i) : 0< w i := Nat.succ_pos _
  have g (j) : Y j≠0 := by intro q;apply d j;rw [q,map_zero]
  have h₀ : N u a≠0 := mk_ne_zero.mpr (h.seed.pos.mono fun _ v => Nat.cast_ne_zero.mpr v.ne')
  have f (j) : Charts T (N u a) (Y j) (N u m) (N u r) (N u w) P :=
    ⟨fun x o => h.fix x (t o),h.unit,c j,equation u m a p,h₀,g j,d j,N_ne _ p,N_ne _ s⟩
  refine amplify h.seed n t (cheap k b) (r:=r) (fun _ => Nat.sub_le _ _)
    (cheap k b).size f v (profitable h.seed.pos (.of_forall p) (.of_forall s) g d ?_)
  filter_upwards [Ultrafilter.eventually_not.mpr z,length_large h.seed v e b] with i v₀ a₀
  obtain ⟨q,d,le,p,y⟩ := not_not.mp v₀
  refine ⟨q,d,?_,p,y⟩
  change ε*rate V i+log (SigmaGale.next (modAt k b (V i)) (a i):ℝ)≤ d
  linarith only [le,a₀]

/-- The full family has the same upper bound as one coordinate, even when
the choice of coordinate varies among places.  Adjoin the argument itself
to handle the empty family uniformly. -/
theorem barrier [Finite J] (h : Direction l a P) (y : ∀ j,Y j∈base l a)
    (d : ∀ j,P (Y j)≠0) (v : 0<ε) (e : 1≤((k:ℝ)+1)*ε) (b : ℕ) :
    ∀ᶠ i in u,¬PaysMany (fun j => (Y j).rep i)
      (fun j => modAt k b (V i)*(P (Y j)).rep i) (toll V a i+3*(ε*rate V i)) := by
  let F : Option J → U u := fun j => j.elim (N u a) Y
  have m (j) : F j∈base l a := by
    cases j with
    | none => exact SigmaQuota.enters _ _
    | some j => exact y j
  have n (j) : P (F j)≠0 := by
    cases j with
    | none => exact h.unit.trans_ne one_ne_zero
    | some j => exact d j
  filter_upwards [barrier_of_nonempty h m n v e b] with i k o
  obtain ⟨q,C,r,g,t⟩ := o
  apply k
  refine ⟨q,C,r,g,?_⟩
  intro w p
  obtain ⟨j,f⟩ := t w p
  exact ⟨some j,f⟩

#print axioms PaysMany
#print axioms entries
#print axioms slopes
#print axioms profitable
#print axioms limit
#print axioms amplify
#print axioms parameters
#print axioms barrier_of_nonempty
#print axioms barrier

end
end SigmaStrand

