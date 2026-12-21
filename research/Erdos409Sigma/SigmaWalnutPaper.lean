import SigmaBeechPaper
import SigmaGaleDrop

/-! Denominator savings for the integral span of derivatives over a broad parameter. -/

/-! Allow broad parameters all the way up to the sixth power of the scale. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

structure Stock (l : Tendsto V u atTop) (a : ℕ → ℕ) : Prop where
  lo : ∀ᶠ i in u,V i≤ a i
  range : ∀ᶠ i in u,a i< V i^6
  broad : Broad u V a

lemma Stock.pos (s : Stock l a) : ∀ᶠ i in u,0< a i := by
  filter_upwards [s.lo,l.eventually (eventually_gt_atTop 0)] with i h g
  exact g.trans_le h

lemma Stock.not_small (s : Stock l a) : ¬SigmaLookup.Small u V plain a := by
  intro e
  obtain ⟨V,m,p⟩ := e 2
  have w := s.broad 1 (fun n => V n ()) (m.mono fun n z => by rw [pow_one];exact z ())
  obtain ⟨i,b,h⟩ := (w.and p).exists
  exact b h

lemma Stock.transcendental (s : Stock l a) : Transcendental (constants l) (variableAt u a) := by
  intro e
  have m := inv_mem (SigmaTables.algebraic e)
  exact SigmaTables.exclude s.pos s.not_small l
    ((SigmaTables.ringAt l).algebraMap_mem ⟨_,m⟩)

structure Direction (l : Tendsto V u atTop) (a : ℕ → ℕ) (P : Derivation ℚ (U u) (U u)) : Prop where
  seed : Stock l a
  fix : ∀ t∈constantField l,P t=0
  unit : P (N u a)=1

theorem direction_exists (s : Stock l a) : ∃ P,Direction l a P := by
  have i : AlgebraicIndependent (constants l) (fun _ : Unit => N u a) :=
    algebraicIndependent_unique_type_iff.mpr s.transcendental
  obtain ⟨D,w⟩ := derivation_of_independent i (fun _ => (1:U u))
  exact ⟨SigmaDouble.rationalDer (l:=l) D,s,fun t h => D.map_algebraMap ⟨t,h⟩,w ()⟩

#print axioms Stock
#print axioms Stock.pos
#print axioms Stock.not_small
#print axioms Stock.transcendental
#print axioms Direction
#print axioms direction_exists
end
end SigmaWalnut

/-! The copy and selection argument uses the sixth power size bound and breadth alone. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

lemma fibres (s : Stock l a) (h : Small u V plain c) (e : Cheap m)
    {r : ℕ → ℕ} (p : ∀ i,r i≤ m (V i)) {X : Set ℕ} (w : X∈u) (d : ℕ) :
    ∃ (n : ℕ) (j : J) (t : ℕ) (S : Finset ℕ),d< S.card ∧
      ∀ x∈S,∃ i∈X,V i=n ∧ c i=j ∧ r i=t ∧ a i=x := by
  let Z (n : ℕ) (j : J) (t : ℕ) := (range (n^6)).filter fun x =>
    ∃ i∈X,V i=n ∧ c i=j ∧ r i=t ∧ a i=x
  by_contra! f
  have b (n j t) : (Z n j t).card≤ d := by
    by_contra! g
    obtain ⟨x,k,w⟩ := f n j t (Z n j t) g
    obtain ⟨i,i₀,v,r,t₀,a₀⟩ := (mem_filter.mp k).2
    exact w i i₀ v r t₀ a₀
  let W (n : ℕ) (j : J) := (range (m n+1)).biUnion (Z n j)
  obtain ⟨k,g⟩ := e d
  have q : ∀ᶠ n : ℕ in atTop,∀ j,(W n j).card^(k+1)≤ n^k := by
    filter_upwards [g] with n v j
    refine (Nat.pow_le_pow_left ?_ _).trans v
    have y := card_biUnion_le_card_mul (range (m n+1)) (Z n j) d (fun i _ => b n j i)
    rwa [card_range,mul_comm] at y
  have z := SigmaDouble.broad_fiber s.broad h W q
  obtain ⟨i,o,t,v⟩ := (z.and (s.range.and (Ultrafilter.mem_coe.mpr w))).exists
  exact o (mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (p i)),
    mem_filter.mpr ⟨mem_range.mpr t,_,v,rfl,rfl,rfl,rfl⟩⟩)

lemma collect (s : Stock l a) (h : Small u V plain c) (e : Cheap m)
    {r : ℕ → ℕ} (p : ∀ i,r i≤ m (V i))
    {H : Type} {b : ℕ → H} {Y : Set ℕ} (y : Y∈u)
    (agree : ∀ i∈Y,∀ j∈Y,V i=V j → c i=c j → r i=r j → b i=b j) :
    Packets u V (single a) b := by
  intro X w d
  obtain ⟨n,j,t,S,l,f⟩ := fibres s h e p (inter_mem w y) (2*d)
  choose z k h₁ h₂ h₃ h₄ using fun i : S => f i i.property
  obtain ⟨m,g⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card S≠0 by
    rw [Fintype.card_coe];omega)
  let q := (Fintype.equivFinOfCardEq g).symm
  let v := z ∘ q
  refine ⟨⟨d,m,v⟩,⟨?_,?_,?_⟩,rfl,fun i => (k (q i)).1⟩
  · exact fun i j => (h₁ (q i)).trans (h₁ (q j)).symm
  · exact fun i j => agree _ (k (q i)).2 _ (k (q j)).2
      ((h₁ _).trans (h₁ _).symm) ((h₂ _).trans (h₂ _).symm) ((h₃ _).trans (h₃ _).symm)
  apply sparse (a ∘ v)
  · intro i j r
    apply q.injective
    exact Subtype.ext ((h₄ _).symm.trans (r.trans (h₄ _)))
  rw [Fintype.card_fin,←g,Fintype.card_coe]
  exact l.le

lemma pick (s : Stock l a) (h : T.Finite) (inc : T⊆constants l)
    (e : Cheap m) (p : ∀ i,r i≤ m (V i)) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample),Samples u v V (single a) (shared T V m r) t := by
  have y (w : ℕ → ℕ) : ∀ᶠ i in u,(N u w).rep i=(w i:ℚ) :=
    eventually_rep_mk _ _
  let Z := {i | (N u (m ∘ V)).rep i=(m (V i):ℚ) ∧ (N u r).rep i=(r i:ℚ)}
  have u₀ : Z∈u := Ultrafilter.mem_coe.mp ((y (m ∘ V)).and (y r))
  have k := SigmaDouble.small_labels l h inc
  have f : Packets u V (single a) (tags (shared T V m r)) := by
    apply collect s k e p u₀
    intro i u j v hn ht hr
    funext x
    rcases x with ⟨x,hx⟩
    change x.rep i=x.rep j
    rcases hx with rfl|rfl|g
    · rw [u.1,v.1,hn]
    · rw [u.2,v.2,hr]
    exact congrFun ht ⟨x,g⟩
  obtain ⟨v,t,b,g,d⟩ := selectRows f
  exact ⟨v,t,b,g,d⟩

lemma copy_bound (e : Samples u v V (single a) T t) (l : Tendsto V u atTop)
    (b : Stock l a) (g : I → Choice t) (i) : axisAt a v g i∈small (rate_top (e.top l)) := by
  apply SigmaDouble.nat_small (a:=a ∘ index t (g i)) (k:=6) (e.top l)
  filter_upwards [(e.projects (g i)).eventually b.range] with n z
  rw [←e.scale (g i)]
  exact z.le

theorem amplify_large (b : Stock l a) (h : T.Finite) (inc : T⊆constants l)
    (e : Cheap m) (p : ∀ i,r i≤ m (V i)) (s : ∀ᶠ n in atTop,m n≤ n^6)
    (f : Charts T (N u a) Y (N u (m ∘ V)) (N u r) W P) (d : 0<ε)
    (z : Benefit V (pair Y W) (rates (N u a) (N u (m ∘ V)) W Y (P Y)) ε) : False := by
  obtain ⟨v,t,o⟩ := pick b h inc e p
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
  have m₀ : Model T (N u a) P (maps o g) (Z v s) (axisAt a v g) D :=
    ⟨co,fun i => pull_at (o.projects (g i)) a,
      fun i _ d => y (g i) _ (Or.inr (Or.inr d)),f.fix,f.axis⟩
  refine limit (o.top l) m₀ f (fun i => y (g i) _ (Or.inl rfl))
    (fun i => y (g i) _ (Or.inr (Or.inl rfl))) ?_ c j (fun i => project o z (g i))
  rintro (i|i)
  · exact sm i
  exact copy_bound o l b g i

#print axioms fibres
#print axioms collect
#print axioms pick
#print axioms copy_bound
#print axioms amplify_large
end
end SigmaWalnut

/-! Account for the extra height of the base argument when choosing a translated coordinate. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

def toll (V a : ℕ → ℕ) (i : ℕ) := log (a i)-rate V i

lemma Stock.bounds (s : Stock l a) :
    ∀ᶠ i in u,0≤ toll V a i ∧ toll V a i≤5*rate V i := by
  filter_upwards [s.pos,s.lo,s.range,l.eventually (eventually_gt_atTop 0)] with i v h g t
  have d := log_le_nat v g.le
  rw [Nat.cast_pow,Real.log_pow] at d
  unfold toll rate
  exact ⟨sub_nonneg.mpr (log_le_nat t h),by norm_num at d; linarith⟩

lemma length_large (s : Stock l a) (p : 0<ε) (e : 1≤((k:ℝ)+1)*ε) (b : ℕ) :
    ∀ᶠ i in u,log (next (modAt k b (V i)) (a i):ℝ)≤ toll V a i+2*(ε*rate V i) := by
  filter_upwards [s.pos,s.bounds,Tiny.const (rate_top l) (log 2) ε p,
    l.eventually (eventually_gt_atTop 0)] with i v h g t
  refine (ceiling v (positive k b (V i))).trans ?_
  have d : 0≤ε*rate V i := mul_nonneg p.le (Real.log_natCast_nonneg _)
  have j := close b e t
  unfold toll at *
  unfold rate at *
  rw [add_max]
  exact max_le (by linarith [h.1]) (by linarith)

#print axioms toll
#print axioms Stock.bounds
#print axioms length_large
end
end SigmaWalnut

/-! No regular algebraic function can earn more than the extra height on a shifted chart. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

lemma Direction.barrier (h : Direction l a P) (y : Y∈base l a) (d : P Y≠0) (v : 0<ε)
    (e : 1≤((k:ℝ)+1)*ε) (b : ℕ) :
    ∀ᶠ i in u,¬Pays (Y.rep i) (modAt k b (V i)*(P Y).rep i) (toll V a i+3*(ε*rate V i)) := by
  by_contra z
  obtain ⟨T,n,t,c⟩ := finite y
  let m := modAt k b ∘ V
  let r := fun i => gap (m i) (a i)
  let w := fun i => next (m i) (a i)
  have p (i) : 0< m i := positive ..
  have s (i) : 0< w i := Nat.succ_pos _
  have g : Y≠0 := by intro q;apply d;rw [q,map_zero]
  have j : N u a≠0 := mk_ne_zero.mpr (h.seed.pos.mono fun _ v => Nat.cast_ne_zero.mpr v.ne')
  have f : Charts T (N u a) Y (N u m) (N u r) (N u w) P :=
    ⟨fun x o => h.fix x (t o),h.unit,c,equation u m a p,j,g,d,N_ne _ p,N_ne _ s⟩
  refine amplify_large h.seed n t (cheap k b) (r:=r) (fun _ => Nat.sub_le _ _)
    (cheap k b).size f v (profitable h.seed.pos (.of_forall p) (.of_forall s) g d ?_)
  filter_upwards [Ultrafilter.eventually_not.mpr z,length_large h.seed v e b] with i v₀ a₀
  obtain ⟨q,d,le,p,y⟩ := not_not.mp v₀
  refine ⟨q,d,?_,p,y⟩
  change ε*rate V i+log (next (modAt k b (V i)) (a i):ℝ)≤ d
  linarith only [le,a₀]

#print axioms Direction.barrier
end
end SigmaWalnut

/-! Averaging over sufficiently many fixed samples absorbs the loss of one term. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

def Priced (V a : ℕ → ℕ) (X : U u) :=
  ∀ ε : ℝ,0<ε → ∀ᶠ i in u,den (X.rep i)≤ toll V a i+ε*rate V i

lemma absorb {R T C B n : ℝ} (v : 0≤ R) (t : T≤5*R)
    (c : C≤ε/4*R) (k : 1≤ n) (w : 20≤ n*ε) (p : 0<ε)
    (h : n*B≤ n*C+(n+1)*(T+ε/4*R)) : B≤ T+ε*R := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le k)
  have a := mul_le_mul_of_nonneg_left c (zero_le_one.trans k)
  have b := mul_le_mul_of_nonneg_right w v
  have d := mul_le_mul_of_nonneg_right k (mul_nonneg p.le v)
  linarith only [h,a,b,d,t,v]

lemma choose (p : 0<ε) : ∃ n : ℕ,1≤(n:ℝ) ∧ 20≤(n:ℝ)*ε := by
  obtain ⟨n,t⟩ := exists_nat_gt (20/ε)
  refine ⟨n+1,?_,?_⟩
  · push_cast; linarith
  push_cast
  linarith only [(div_lt_iff₀ p).mp t,p]

#print axioms Priced
#print axioms absorb
#print axioms choose
end
end SigmaWalnut

/-! Use an arbitrary common offset and all fixed natural samples to control the slope and regular extrapolations. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

lemma forecast (s : Stock l a) (p : 0<ε) (x : ℕ → ℚ) (r : Z∈regular l)
    (h : ∀ b : ℕ,∀ᶠ i in u,den (x i+b*Y.rep i)≤ toll V a i+ε/4*rate V i) :
    ∀ᶠ i in u,den (Y.rep i)≤ toll V a i+ε*rate V i ∧
      den (x i+Z.rep i*Y.rep i)≤ toll V a i+ε*rate V i := by
  obtain ⟨n,k,w⟩ := choose p
  have g (j : Fin (n+1)) := h j.val
  have q := Tiny.add (Tiny.const (rate_top l) (log n.factorial)) (mem_regular.mp r)
  filter_upwards [eventually_all.mpr g,s.bounds,q (ε/4) (by positivity)] with i f t c
  have b (j : Fin (n+1)) :
      log (SigmaBeech.atIndex (x i) (Y.rep i) j).den≤ toll V a i+ε/4*rate V i := by
    specialize f j
    rw [den_eq] at f
    exact f
  obtain ⟨d,e⟩ := SigmaBeech.line (x i) (Y.rep i) (Z.rep i) b
  have v : 0≤ rate V i := Real.log_natCast_nonneg _
  rw [den_eq,den_eq]
  have m : log n.factorial≤ε/4*rate V i := (le_add_of_nonneg_right
    (SigmaDenominators.cost_pos (Z.rep i))).trans c
  exact ⟨absorb v t.2 m k w p d,absorb v t.2 c k w p e⟩

#print axioms forecast
end
end SigmaWalnut

/-! A derivative of an integral algebraic function saves a full scale in its denominator relative to the argument. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

lemma Stock.clear (s : Stock l a) (t : X∈regular l) : Priced V a X := by
  intro ε p
  filter_upwards [s.bounds,mem_regular.mp t ε p] with i q b
  rw [den_eq]
  exact b.trans (le_add_of_nonneg_left q.1)

lemma Direction.shift (h : Direction l a P) (y : Y∈base l a) (d : P Y≠0)
    (r : Y∈regular l) (v : 0<ε) (e : 1≤((k:ℝ)+1)*ε) (b : ℕ) :
    ∀ᶠ i in u,den (modAt k b (V i)*(P Y).rep i)≤ toll V a i+5*(ε*rate V i) := by
  have n : Y≠0 := by intro z;apply d;rw [z,map_zero]
  filter_upwards [h.barrier y d v e b,mem_regular.mp r ε v,away n,away d] with i f t q w
  have m : (modAt k b (V i):ℚ)*(P Y).rep i≠0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (positive ..).ne') w
  have u := (SigmaExcess.control (Y.rep i) (modAt k b (V i)*(P Y).rep i)).1
  rw [den_eq]
  by_contra! j
  apply f
  refine ⟨_,_,?_,earn_mean _ _,SigmaExcess.test q m⟩
  linarith only [u,t,j]

theorem Direction.price (h : Direction l a P) (y : Y∈base l a) (r : Y∈regular l) :
    Priced V a (P Y) := by
  by_cases d : P Y=0
  · rw [d]
    exact h.seed.clear (zero_mem _)
  intro ε p
  let c := ε/20
  have v : 0< c := by unfold c; positivity
  obtain ⟨k,t⟩ := exists_nat_gt (1/c)
  have g : 1≤((k:ℝ)+1)*c := by linarith only [(div_lt_iff₀ v).mp t,v]
  let x := fun i => (modAt k 0 (V i):ℚ)*(P Y).rep i
  suffices e : ∀ b : ℕ,∀ᶠ i in u,den (x i+b*(P Y).rep i)≤ toll V a i+ε/4*rate V i from
    (forecast h.seed p x (Z:=0) (zero_mem _) e).mono fun _ o => o.1
  intro b
  filter_upwards [h.shift y d r v g b] with i u
  have w : x i+b*(P Y).rep i=modAt k b (V i)*(P Y).rep i := by
    unfold x modAt
    push_cast
    ring
  rw [w,show ε/4*rate V i=5*(c*rate V i) by unfold c; ring]
  exact u

#print axioms Stock.clear
#print axioms Direction.shift
#print axioms Direction.price
end
end SigmaWalnut

/-! All fixed natural coefficients may now be replaced by any regular element. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

lemma formula (X Y Z : U u) :
    ∀ᶠ i in u,X.rep i+Z.rep i*Y.rep i=(X+Z*Y).rep i := by
  apply mk_eq_iff.mp
  conv_rhs => rw [←mk_rep X,←mk_rep Z,←mk_rep Y,←map_mul,←map_add]
  rfl

lemma nat (m : ℕ) : ∀ᶠ i in u,(m:ℚ)=(m:U u).rep i := by
  apply mk_eq_iff.mp
  exact map_natCast (liftQ u) m

theorem extrapolate (s : Stock l a) (r : Z∈regular l)
    (h : ∀ b : ℕ,Priced V a (X+(b:U u)*Y)) : Priced V a (X+Z*Y) := by
  intro ε p
  have f (b : ℕ) : ∀ᶠ i in u,den (X.rep i+b*Y.rep i)≤ toll V a i+ε/4*rate V i := by
    filter_upwards [h b (ε/4) (by positivity),formula X Y b,nat (u:=u) b] with i t w n
    rwa [←w,←n] at t
  filter_upwards [forecast s p X.rep r f,formula X Y Z] with i t w
  rw [←w]
  exact t.2

#print axioms formula
#print axioms nat
#print axioms extrapolate
end
end SigmaWalnut

/-! A translation invariant induction upgrades an additive family of denominator bounds to its full integral span. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

theorem span {B L : Type} [CommRing B] [Field L] [Algebra B L]
    (s : Stock l a) (φ : L →+* U u) (g : B →+ L)
    (reg : ∀ b,φ (algebraMap B L b)∈regular l)
    (pr : ∀ b,Priced V a (φ (g b))) {y : L}
    (j : y∈Submodule.span B (Set.range g)) : Priced V a (φ y) := by
  let H (z : L) := ∀ x : U u,(∀ b,Priced V a (x+φ (g b))) →
    ∀ r : B,Priced V a (x+φ (r • z))
  have w : H y := by
    induction j using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      intro x t r
      rw [Algebra.smul_def,map_mul]
      apply extrapolate s (reg r)
      intro i
      have e := t (i • b)
      rwa [map_nsmul,map_nsmul,nsmul_eq_mul] at e
    | zero =>
      intro x t r
      simpa only [map_zero,smul_zero] using t 0
    | add y z _ _ hy hz =>
      intro x t r
      rw [smul_add,map_add,←add_assoc]
      apply hz
      intro b
      rw [add_right_comm]
      apply hy
      intro c
      rw [add_assoc,←map_add,←map_add]
      exact t _
    | smul t z _ hz =>
      intro x k r
      rw [smul_smul]
      exact hz x k _
  simpa only [zero_add,one_smul] using w 0 (fun b => by simpa only [zero_add] using pr b) 1

#print axioms span
end
end SigmaWalnut

/-! One denominator saving holds on the whole module of derivatives, with no dependence on the number of summands. -/

namespace SigmaWalnut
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
open SigmaPaint (Sparse)
open SigmaGale
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}
variable {Z : U u}

theorem Direction.combined {B L : Type} [CommRing B] [Field L] [Algebra B L] [Algebra ℚ L]
    (h : Direction l a P) (φ : L →+* U u) (D : Derivation ℚ L L)
    (reg : ∀ b,φ (algebraMap B L b)∈regular l)
    (mem : ∀ b,φ (algebraMap B L b)∈base l a)
    (agree : ∀ x,φ (D x)=P (φ x)) {y : L}
    (j : y∈Submodule.span B (Set.range fun b => D (algebraMap B L b))) :
    Priced V a (φ y) := by
  let g := D.toLinearMap.toAddMonoidHom.comp (algebraMap B L).toAddMonoidHom
  apply span h.seed φ g reg _ j
  intro b
  change Priced V a (φ (D (algebraMap B L b)))
  rw [agree]
  exact h.price (mem b) (reg b)

#print axioms Direction.combined
end
end SigmaWalnut
