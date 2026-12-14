import SigmaPrefixListAll

/-! The first state can be specified on its own. On a branch with six samples the same content argument as for an extension recovers integral models of its factors. -/

namespace SigmaStateLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}

structure State (P : ℚ[X]) (L : ℤ) : Prop where
  deg : P.natDegree=5
  lc : P.leadingCoeff=(L:ℚ)
  whole : Whole P

lemma State.translate (w : State P L) (z : ℤ) : State (move z P) L := by
  obtain ⟨F,m⟩ := w.whole
  exact ⟨(SigmaLocalShape.move_deg _ _).trans w.deg,
    (SigmaLocalShape.move_lc _ _).trans w.lc,_,SigmaShifts.slide_model m z⟩

lemma first (w : State P L) (v : L.natAbs≤ N) (e : start g=P)
    (y : Samples N g S) (h : 5< S.card) : Good g ∧ Modelled g L := by
  obtain ⟨F,r⟩ := w.whole
  have z : Models F (start g) := e.symm ▸ r
  have d : F.natDegree=5 := z.degree.trans ((congrArg natDegree e).trans w.deg)
  have t : (start g).leadingCoeff=(L:ℚ) := by rw [e,w.lc]
  have b : F.leadingCoeff=L := by exact_mod_cast z.lc.symm.trans t
  obtain ⟨a,k⟩ := SigmaLocalLift.active y z (by rw [b];exact v) d h
  have l : total g=5 := (SigmaIntegralPaths.degree a k).symm.trans (z.degree.symm.trans d)
  unfold total at l
  have q : SigmaIntegralPaths.PrimeSamples g.1 S := by
    refine ⟨a,by omega,?_⟩
    intro i p
    obtain ⟨_,x,_,s,u,_⟩ := y i p
    exact ⟨x,s.primeQ,u⟩
  have j : SigmaIntegralPaths.PrimeSamples g.2 S := by
    refine ⟨k,by omega,?_⟩
    intro i p
    obtain ⟨_,_,x,s,_,u⟩ := y i p
    exact ⟨x,s.primeA,u⟩
  obtain ⟨⟨A,o⟩,⟨D,c⟩⟩ := SigmaIntegralPaths.factors j q ⟨F,z⟩
  have p : Models D g.1 := c
  have u : Models A g.2 := o
  refine ⟨by unfold Good;omega,D,A,p,u,p.primitive q,u.primitive j,?_⟩
  rw [start,leadingCoeff_mul,leadingCoeff_pow,p.lc,u.lc] at t
  exact_mod_cast t

#print axioms State.translate
#print axioms first
end
end SigmaStateLift

/-! Fix a list meeting every integral prefix of two transitions with small leading coefficient. Any polynomial branch above a single state and outside the list is limited to five inputs in the first positive window. -/

namespace SigmaStateLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}

def Meets (N B K : ℕ) (D : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ → ∀ Z L t,Trail B 2 Z L t Q₀ A₀ →
    ∃ i,2≤ i ∧ i≤ K+2 ∧ (Q₀ i,A₀ i)∈D

lemma each (m : ∀ t∈S,t≤ N ∧ Reject N K Z D₀ t) (p : i≤2) : Samples N (Z i) S := by
  intro t h
  obtain ⟨c,Q₀,A₀,w,d,_⟩ := m t h
  exact ⟨c,_,_,w.row i (by omega),d i p⟩

lemma chain (n : 23≤ N) (b : Bound B L) (l : B≤ N)
    (w : State P L) (r : SigmaContinuation.Path P 2 Z)
    (m : ∀ t∈S,t≤ N ∧ Reject N K Z D₀ t) (h : 5< S.card) :
    SigmaLocalShape.Chain 2 B Z L := by
  have a (i) (p : i≤2) : Good (Z i) ∧ Modelled (Z i) L := by
    induction i with
    | zero => exact first w (b.height.trans l) r.first (each m p) h
    | succ i ih =>
      obtain ⟨x,y⟩ := ih (by omega)
      exact SigmaLocalLift.lift x y (b.height.trans l) (r.step i p) (each m p) h
  obtain ⟨t,j⟩ := card_pos.mp (by omega : 0< S.card)
  obtain ⟨_,Q₀,A₀,v,d,_⟩ := m t j
  have o := SigmaShortStart.family (fun i q => (a i q).1) r.step
  exact ⟨SigmaLongPaths.regular n o (d.sample v (by omega)),b,fun i q => (a i q).2⟩

theorem limited (n : 23≤ N) (b : Bound B L) (l : B≤ N)
    (e : Meets N B K D₀) (w : State P L) (r : SigmaContinuation.Path P 2 Z)
    (m : ∀ t∈S,t≤ N ∧ Reject N K Z D₀ t) : S.card≤5 := by
  by_contra! h
  have y := chain n b l w r m h
  obtain ⟨t,j⟩ := card_pos.mp (by omega : 0< S.card)
  obtain ⟨_,Q₀,A₀,v,d,f⟩ := m t j
  obtain ⟨i,u,a,c⟩ := e Q₀ A₀ v Z L t ⟨y,d⟩
  exact f i u a c

#print axioms each
#print axioms chain
#print axioms limited
end
end SigmaStateLift

/-! A single small-leading-coefficient state has at most six times the one-step budget many avoiding inputs in the first window. Use the continuation theorem only for two transitions. -/

namespace SigmaStateLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}

def Miss (N K : ℕ) (D : Finset (ℕ × ℕ)) (x : ℚ) :=
  ∃ Q₀ A₀,Run N (K+2) Q₀ A₀ ∧ x=(A₀ 0:ℚ)*Q₀ 0^2 ∧ Avoids (K+2) Q₀ A₀ D

def localSet (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) :=
  (Icc 1 N).filter (fun t : ℕ => Miss N K D (P.eval (t:ℚ)))

def nodes (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) (Z : ℕ → Frame) :=
  (Icc 1 N).filter (fun t => SigmaContinuation.Path P 2 Z ∧ Reject N K Z D t)

lemma bound (n : 23≤ N) (b : Bound B L) (l : B≤ N)
    (e : Meets N B K D₀) (w : State P L) (Z : ℕ → Frame) :
    (nodes N K D₀ P Z).card≤5 := by
  by_cases h : SigmaContinuation.Path P 2 Z
  · apply limited n b l e w h
    intro t j
    obtain ⟨c,_,y⟩ := mem_filter.mp j
    exact ⟨(mem_Icc.mp c).2,y⟩
  simp [nodes,h]

theorem one (g : 0< k) (n : 23≤ N) (b : Bound (budget k N) L)
    (e : Meets N (budget k N) K D₀) (w : State P L) (x : Lifted N 5 2 k) :
    (localSet N K D₀ P).card≤ budget k N*6 := by
  have l := (Nat.le_self_pow g.ne' _).trans (SigmaShortStart.max_pow g N)
  obtain ⟨D,E,c,h,j⟩ := x P w.deg.le
  have a : (E ∩ Icc 1 N).card^k≤ N := by
    apply h 0 _ inter_subset_left
    intro t m
    have o := mem_Icc.mp (mem_inter.mp m).2
    omega
  have r : D.card≤ budget k N := (Nat.le_nthRoot_iff g.ne').mpr c
  have s : (E ∩ Icc 1 N).card≤ budget k N := (Nat.le_nthRoot_iff g.ne').mpr a
  have f : localSet N K D₀ P ⊆ (E ∩ Icc 1 N) ∪ D.biUnion (nodes N K D₀ P) := by
    intro t y
    obtain ⟨m,Q₀,A₀,u,o,p⟩ := mem_filter.mp y
    by_cases z : t∈E
    · exact mem_union_left _ (mem_inter.mpr ⟨z,m⟩)
    have v := (mem_Icc.mp m).2.trans (Nat.le_self_pow (by decide : (2:ℕ)≠0) _)
    have d : Run N 2 Q₀ A₀ :=
      ⟨fun i hi => u.row i (by omega),fun i hi => u.step i (by omega)⟩
    obtain ⟨Z,i₀,j₀,k₀⟩ := j t v z Q₀ A₀ d o
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨Z,i₀,mem_filter.mpr ⟨m,j₀,Q₀,A₀,u,k₀,p⟩⟩)
  have o := (card_biUnion_le_card_mul D _ _ (fun Z _ => bound n b l e w Z)).trans
    (Nat.mul_le_mul_right _ r)
  exact (card_le_card f).trans ((card_union_le _ _).trans ((Nat.add_le_add s o).trans
    (show budget k N+budget k N*5≤ budget k N*6 by omega)))

#print axioms bound
#print axioms one
end
end SigmaStateLift

/-! No restriction on the size of an integral input remains after using the twenty-five windows around the roots. The bound counts avoiding inputs, with a starting polynomial chosen after the exceptional list. -/

namespace SigmaStateLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}


lemma box {x : ℚ} (p : Miss N K D₀ x) : ∃ n : ℕ,x=(n:ℚ) ∧ n≤ N^5 := by
  obtain ⟨Q₀,A₀,u,e,_⟩ := p
  have h := u.row 0 (Nat.zero_le _)
  exact ⟨_,by rw [e];push_cast;rfl,h.size⟩

def unionSet (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) :=
  (SigmaShifts.tiles N P).biUnion (fun z =>
    (localSet N K D (move z P)).image (fun t : ℕ => z+(t:ℤ)))

lemma contains (n : 0< N) (w : State P L) (l : L≠0)
    (p : Miss N K D₀ (P.eval (z:ℚ))) : z∈unionSet N K D₀ P := by
  obtain ⟨m,e,x⟩ := box p
  obtain ⟨s,r,u,a,b,t⟩ := SigmaShifts.cover n w.deg w.lc l e x
  refine mem_biUnion.mpr ⟨s,r,mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,?_⟩,t.symm⟩⟩
  rw [SigmaLocalShape.move_eval,show (u:ℚ)+s=z by rw [add_comm];exact_mod_cast t.symm]
  exact p

theorem global (g : 0< k) (n : 23≤ N) (b : Bound (budget k N) L)
    (e : Meets N (budget k N) K D₀) (w : State P L) (x : Lifted N 5 2 k) :
    (unionSet N K D₀ P).card≤150*budget k N := by
  apply (card_biUnion_le_card_mul _ _ (budget k N*6) _).trans
  · apply (Nat.mul_le_mul_right _ (SigmaShifts.tiles_card N P)).trans
    omega
  intro z _
  exact card_image_le.trans (one g n b e (w.translate z) x)

theorem natural (g : 0< k) (n : 23≤ N) (b : Bound (budget k N) L)
    (e : Meets N (budget k N) K D₀) (w : State P L) (x : Lifted N 5 2 k)
    (s : ∀ t∈S,Miss N K D₀ (P.eval (t:ℚ))) :
    S.card≤150*budget k N := by
  apply le_trans _ (global g n b e w x)
  apply card_le_card_of_injOn (fun t : ℕ => (t:ℤ))
  · intro t j
    exact contains (by omega) w b.nz (by simpa using s t j)
  exact (Int.ofNat_injective).injOn

#print axioms box
#print axioms contains
#print axioms global
#print axioms natural
end
end SigmaStateLift
