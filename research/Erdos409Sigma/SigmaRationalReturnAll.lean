import SigmaRationalMeshAll

/-! Control rational displacements by the same real-root windows as for integer displacements. -/

namespace SigmaRationalReturn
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
open SigmaLongPaths (invLine inverse)
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)
open SigmaRationalMesh (chart node step Paired)
open SigmaSafeSamples (bad bad_card realPoly)
open SigmaShifts (charts)
open SigmaTurning (pick)
open SigmaTranslated (Match)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}
variable {δ η : ℚ}

lemma crossing {U : ℝ[X]} (a : 0< U.eval α) (b : U.eval β≤0) :
    ∃ w∈U.roots,min α β≤ w ∧ w≤ max α β := by
  have u : U≠0 := by intro z;rw [z,eval_zero] at a;exact a.false
  rcases le_total α β with k|k
  · obtain ⟨w,⟨j,h⟩,r⟩ := intermediate_value_Icc' k U.continuous.continuousOn
      (show (0:ℝ)∈Set.Icc (U.eval β) (U.eval α) from ⟨b,a.le⟩)
    exact ⟨w,(mem_roots u).mpr r,(min_le_left _ _).trans j,h.trans (le_max_right _ _)⟩
  obtain ⟨w,⟨j,h⟩,r⟩ := intermediate_value_Icc k U.continuous.continuousOn
    (show (0:ℝ)∈Set.Icc (U.eval β) (U.eval α) from ⟨b,a.le⟩)
  exact ⟨w,(mem_roots u).mpr r,(min_le_right _ _).trans j,h.trans (le_max_left _ _)⟩

lemma real_value (P : ℚ[X]) (x : ℚ) :
    (realPoly P).eval (x:ℝ)=((P.eval x:ℚ):ℝ)-1 := by
  simp [realPoly]
  exact eval_map_apply (Rat.castHom ℝ) x

theorem safe (e : 1< P.eval (t:ℚ)) (h : t∉bad P R) (l : |δ|≤ R) :
    1< P.eval ((t:ℚ)+δ) := by
  by_contra! y
  have a : 0<(realPoly P).eval ((t:ℚ):ℝ) := by
    rw [real_value,sub_pos];exact_mod_cast e
  have b : (realPoly P).eval (((t:ℚ)+δ:ℚ):ℝ)≤0 := by
    rw [real_value,sub_nonpos];exact_mod_cast y
  obtain ⟨w,j,x,v⟩ := crossing a b
  push_cast at x v
  have g : |(δ:ℝ)|≤(R:ℝ) := by exact_mod_cast l
  obtain ⟨g₁,g₂⟩ := abs_le.mp g
  have s : (t:ℤ)-R≤⌊w⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact (le_min (by linarith) (by linarith)).trans x
  have r : ⌊w⌋≤(t:ℤ)+R := by
    have u := Int.floor_le_floor (v.trans (show max (t:ℝ) (t+δ)≤((t+R:ℤ):ℝ) by
      push_cast
      exact max_le (by linarith) (by linarith)))
    rwa [Int.floor_intCast] at u
  exact h (mem_biUnion.mpr ⟨w,Multiset.mem_toFinset.mpr j,
    mem_image.mpr ⟨(t:ℤ),mem_Icc.mpr (by omega),by simp⟩⟩)

#print axioms crossing
#print axioms real_value
#print axioms safe
end
end SigmaRationalReturn

/-! Strengthen the chart guarantee to all nearby rational inputs without increasing the number of exceptional pairs. -/

namespace SigmaRationalReturn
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
open SigmaLongPaths (invLine inverse)
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)
open SigmaRationalMesh (chart node step Paired)
open SigmaSafeSamples (bad bad_card realPoly)
open SigmaShifts (charts)
open SigmaTurning (pick)
open SigmaTranslated (Match)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}
variable {δ η : ℚ}

def Near (f : Frame) (t R : ℕ) :=
  ∀ δ : ℚ,|δ|≤ R → 1< f.1.eval ((t:ℚ)+δ) ∧ 1< f.2.eval ((t:ℚ)+δ)

lemma Near.clear (v : Near f t R) : Clear f t R := by
  intro z p
  have e : |(z:ℚ)|≤ R := by
    have r : |z|≤(R:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast r
  simpa only [Int.cast_add,Int.cast_natCast] using v z e

lemma one_chart (h : 2≤ B) (l : B≤ N) (b : EntryBound N B) (f : Frame) :
    ∃ E : Finset ℕ,E.card≤ B^145 ∧
    ∀ t,1≤ t → t≤ N → t∉E → Good f → ∀ q a,Row N q a → Record f t q a → (Free N B f t ∧ Near f t (B^140)) := by
  by_cases w : Good f
  swap
  · exact ⟨∅,by simp,fun _ _ _ _ z => (w z).elim⟩
  obtain ⟨Y,v,y⟩ := SigmaLocalLift.extend w l b
  refine ⟨Y ∪ (bad f.1 (B^140) ∪ bad f.2 (B^140)),?_,?_⟩
  · apply (card_union_le _ _).trans
    apply le_trans _ (SigmaLocalLift.room h)
    apply Nat.add_le_add v
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (bad_card _ _) (bad_card _ _)).trans
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ (by unfold Good at w;omega)
  intro t t₀ t₁ m _ q a d e
  simp only [mem_union,not_or] at m
  have v : Near f t (B^140) := by
    intro δ p
    exact ⟨safe (by rw [e.1];exact_mod_cast d.primeQ.one_lt) m.2.1 p,
      safe (by rw [e.2];exact_mod_cast d.primeA.one_lt) m.2.2 p⟩
  exact ⟨⟨v.clear,y t t₀ t₁ m.1⟩,v⟩

def Strong (N B : ℕ) (D : Finset (ℕ × ℕ)) :=
  ∀ f∈charts N B,Good f → ∀ t,1≤ t → t≤ N →
    ∀ q a,Row N q a → Record f t q a → (q,a)∉D → (Free N B f t ∧ Near f t (B^140))

theorem all_charts (p : 2≤ B) (n : B≤ N) (v : EntryBound N B) :
    ∃ D : Finset (ℕ × ℕ),D.card≤ B^327 ∧ Strong N B D := by
  choose E c y using one_chart p n v
  refine ⟨(charts N B).biUnion (fun f => (E f).image (pick f)),?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ (fun f _ => card_image_le.trans
      (c f))).trans (SigmaLocalLift.list_bound p N)
  intro f l w t t₀ t₁ q a r e h
  exact y f t t₀ t₁ (fun u => h (mem_biUnion.mpr ⟨f,l,mem_image.mpr ⟨t,u,e.pick_eq⟩⟩)) w q a r e

lemma Strong.uniform (r : Strong N B D₀) : Uniform N B D₀ :=
  fun f h w t j p q a m e l => (r f h w t j p q a m e l).1

lemma unshift (c : (t:ℤ)=z+u) (k : Near (shift z f) u R) : Near f t R := by
  intro δ h
  have e : (u:ℚ)+δ+z=t+δ := by
    rw [add_right_comm,add_comm (u:ℚ) (z:ℚ)]
    have l : (z:ℚ)+u=t := by exact_mod_cast c.symm
    rw [l]
  simpa only [shift,SigmaLocalShape.move_eval,e] using k δ h

theorem near (v : Strong N B D₀) (w : Chain K B Z L)
    (l : 2≤ i) (p : i≤ K) (n : 0< N) (r : Row N q a) (e : Record (Z i) t q a)
    (o : (q,a)∉D₀) : Near (Z i) t (B^140) := by
  obtain ⟨z,y,b,h,c,j⟩ := SigmaShifts.window w l p n r e
  exact unshift c (v _ j ((w.good i p).shifted z) y b h q a r
    (SigmaShifts.record_shift e c) o).2

#print axioms Near.clear
#print axioms one_chart
#print axioms all_charts
#print axioms Strong.uniform
#print axioms unshift
#print axioms near
end
end SigmaRationalReturn

/-! On the new grid all samples needed for replay stay in the rational windows and retain integral coordinates. -/

namespace SigmaRationalReturn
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
open SigmaLongPaths (invLine inverse)
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)
open SigmaRationalMesh (chart node step Paired)
open SigmaSafeSamples (bad bad_card realPoly)
open SigmaShifts (charts)
open SigmaTurning (pick)
open SigmaTranslated (Match)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}
variable {δ η : ℚ}

lemma radius (w : Chain K B Z L) (h : Sample N K Z t) (p : i≤ K)
    (a : z.natAbs≤ B^69) (b : m≤ B) :
    |(chart (Z i) t z).eval (m:ℚ)-t|≤((B^140:ℕ):ℚ) := by
  obtain ⟨F,v,r⟩ := w.axis_model p
  have e := SigmaRationalMesh.displacement (w.good _ p)
    (SigmaRationalMesh.node_value h p) v z (m:ℚ)
  have g : 1≤|(F.leadingCoeff:ℚ)| := by
    have k : 1≤|F.leadingCoeff| := by
      have x := ne_zero_of_dvd_ne_zero w.nz r
      rcases le_total 0 F.leadingCoeff with l|l
      · rw [abs_of_nonneg l];omega
      rw [abs_of_nonpos l];omega
    exact_mod_cast k
  apply (le_mul_of_one_le_left (abs_nonneg _) g).trans
  rw [←abs_mul,e,abs_mul,Nat.abs_cast]
  have y : |z|≤((B^69:ℕ):ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  have u : (B^69:ℕ)*B≤ B^140 := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by have := w.two;omega) (by decide)
  exact (mul_le_mul (show |(z:ℚ)|≤((B^69:ℕ):ℚ) by exact_mod_cast y)
    (by exact_mod_cast b : (m:ℚ)≤ B) (by positivity) (by positivity)).trans (by exact_mod_cast u)

structure Segment (N B K i j t : ℕ) (Z : ℕ → Frame) (P : ℚ[X]) : Prop where
  run : Regular K Z
  sample : Sample N K Z t
  last : j≤ K
  origin : P.eval 0=t
  back : Return (pull P (Z i)) (pull P (Z j)) 1
  whole : ∀ r,i≤ r → r≤ j → Whole (pull P (Z r)).1 ∧ Whole (pull P (Z r)).2
  valid : ∀ r,i≤ r → r≤ j → ∀ m : ℕ,m≤ B →
    1<(pull P (Z r)).1.eval ((m:ℤ):ℚ) ∧ 1<(pull P (Z r)).2.eval ((m:ℤ):ℚ)

lemma segment (w : Chain K B Z L) (h : Sample N K Z t) (n : B≤ N)
    (a : i≤ j) (b : j≤ K) (v : Paired (Z i) (Z j) t)
    (d : (step (Z i) (Z j) t).natAbs≤ B^69)
    (s : ∀ r≤ K,Near (Z r) t (B^140)) :
    Segment N B K i j t Z (chart (Z i) t (step (Z i) (Z j) t)) := by
  have p := a.trans b
  have g := SigmaRationalMesh.grid w h n p (step (Z i) (Z j) t)
  refine ⟨w.toRegular,h,b,g.1,v.returns (w.good _ p) (w.good _ b)
    (SigmaRationalMesh.node_value h p) (SigmaRationalMesh.node_value h b),
    fun r e l => SigmaRationalMesh.integral w h g v.start e (l.trans b),?_⟩
  intro r _ l m u
  have x := s r (l.trans b) _ (radius w h p d u)
  simpa only [pull,eval_comp,Int.cast_natCast,add_sub_cancel] using x

#print axioms radius
#print axioms segment
end
end SigmaRationalReturn

/-! Compare translated integral rows to later prime rows. Propagation uses uniqueness of the two factors in a product of one prime and a squared prime. -/

namespace SigmaRationalReturn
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
open SigmaLongPaths (invLine inverse)
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)
open SigmaRationalMesh (chart node step Paired)
open SigmaSafeSamples (bad bad_card realPoly)
open SigmaShifts (charts)
open SigmaTurning (pick)
open SigmaTranslated (Match)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}
variable {δ η : ℚ}

lemma Segment.forward (e : Segment N B K i j t Z P)
    (x : Match (pull P (Z r)) (Z q) m t) (u : i≤ r) (v : r< j) (l : q< K) (c : m≤ B) :
    Match (pull P (Z (r+1))) (Z (q+1)) m t := by
  obtain ⟨⟨F,y⟩,⟨G,z⟩⟩ := e.whole (r+1) (by omega) v
  obtain ⟨p,a,h,k⟩ := e.sample (q+1) l
  have b := e.valid (r+1) (by omega) v m c
  apply SigmaTranslated.match_start y z k h b.1 b.2
  rw [SigmaQuinticOffsets.step_pull (e.run.step r (v.trans_le e.last)) P,e.run.step q l]
  simp only [finish,eval_sub,eval_add,eval_mul,eval_pow,eval_one,x.1,x.2]

lemma Segment.follow (e : Segment N B K i j t Z P)
    (x : Match (pull P (Z i)) (Z q) m t) (v : i+d≤ j) (l : q+d≤ K) (c : m≤ B) :
    Match (pull P (Z (i+d))) (Z (q+d)) m t := by
  induction d with
  | zero => exact x
  | succ d ih =>
    rw [Nat.add_succ,Nat.add_succ]
    exact e.forward (ih (by omega) (by omega)) (by omega) (by omega) (by omega) c

theorem Segment.repeat (e : Segment N B K i (i+d) t Z P) (v : i+m*d≤ K) (c : m≤ B) :
    Match (pull P (Z i)) (Z (i+m*d)) m t := by
  induction m with
  | zero => simp [Match,pull,eval_comp,e.origin]
  | succ m ih =>
    rw [Nat.succ_mul,←add_assoc] at v ⊢
    have y := e.follow (ih (by omega) (by omega)) le_rfl v (by omega)
    have x := e.back m
    rw [Nat.cast_succ]
    exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩

#print axioms Segment.forward
#print axioms Segment.follow
#print axioms Segment.repeat
end
end SigmaRationalReturn

/-! The linear coordinate of a replay gives a progression of primes. The modulus can be chosen after the two visits have been found. -/

namespace SigmaRationalReturn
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
open SigmaLongPaths (invLine inverse)
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)
open SigmaRationalMesh (chart node step Paired)
open SigmaSafeSamples (bad bad_card realPoly)
open SigmaShifts (charts)
open SigmaTurning (pick)
open SigmaTranslated (Match)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}
variable {δ η : ℚ}

lemma prime (e : Segment N B K i (i+d) t Z (chart (Z i) t z))
    (v : i+m*d≤ K) (c : m≤ B) :
    ∃ q : ℕ,q.Prime ∧ N< q ∧ (node (Z i) t:ℤ)+m*z=q := by
  obtain ⟨q,a,h,k⟩ := e.sample _ v
  have b := e.run.good i (by have := e.last;omega)
  have r := e.repeat v c
  have j := SigmaRationalMesh.chart_eval b t z (m:ℚ)
  simp only [Match,pull,eval_comp,Int.cast_natCast] at r
  rcases b.pick.2 with p|p
  · rw [p,r.1,k.1] at j
    refine ⟨q,h.primeQ,h.lowQ,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [mul_comm (m:ℚ)]
    exact j.symm
  rw [p,r.2,k.2] at j
  refine ⟨a,h.primeA,h.lowA,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [mul_comm (m:ℚ)]
  exact j.symm

theorem obstruction (e : Segment N B K i (i+d) t Z (chart (Z i) t z))
    (r : z≠0) (n : B≤ N) (a : i+d≤ H) (l : M*H≤ K) (b : M≤ B)
    (c : (z.natAbs.divisors.card+1)^2≤ M) : False := by
  apply SigmaShortProgression.cannot (node (Z i) t) r c (b.trans n)
  intro m s
  have v : i+m*d≤ K := by
    apply le_trans _ l
    apply le_trans _ (Nat.mul_le_mul_right H (show m+1≤ M from s))
    rw [Nat.succ_mul,add_comm (m*H) H]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  exact prime e v (s.le.trans b)

lemma enough (p : 0< k) (l : B≤ K^k) (m : M^(2*k)≤ B) (h : H^(2*k)≤ B) :
    M*H≤ K := by
  apply (Nat.pow_le_pow_iff_left (by omega : 2*k≠0)).mp
  rw [mul_pow,show K^(2*k)=K^k*K^k by rw [mul_comm 2 k,pow_mul,sq]]
  exact Nat.mul_le_mul (m.trans l) (h.trans l)

#print axioms prime
#print axioms obstruction
#print axioms enough
end
end SigmaRationalReturn

/-! A regular integral quintic path with a safe sample cannot have length exceeding any fixed power of the scale. -/

namespace SigmaRationalReturn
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
open SigmaLongPaths (invLine inverse)
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)
open SigmaRationalMesh (chart node step Paired)
open SigmaSafeSamples (bad bad_card realPoly)
open SigmaShifts (charts)
open SigmaTurning (pick)
open SigmaTranslated (Match)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}
variable {δ η : ℚ}

def Limit (B k : ℕ) :=
  ∀ N K Z L t,B≤ N → B≤ K^k → Chain K B Z L → Sample N K Z t →
    (∀ r≤ K,Near (Z r) t (B^140)) → False

theorem shorter (k : ℕ) (p : 0< k) : ∀ᶠ B : ℕ in atTop,Limit B k := by
  have g : 0<2*k := by omega
  filter_upwards [SigmaQuinticOffsets.subpower 1 (2*k) g,
    SigmaShortProgression.modulus 69 (2*k) g] with B q y
  intro N K Z L t n v w h s
  have x := q L w.nz (by simpa using w.height)
  have f := (Nat.le_self_pow g.ne' _).trans x
  have a : 2*width L+1≤ K := by
    apply (Nat.pow_le_pow_iff_left p.ne').mp
    exact (Nat.pow_le_pow_right (by omega : 0<2*width L+1) (by omega : k≤2*k)).trans
      (x.trans v)
  obtain ⟨i,j,b,l,e⟩ := SigmaRationalMesh.pair w h a
  have c : j≤ K := by omega
  have m : j≤ B^62 := (show j≤ B by omega).trans (Nat.le_self_pow (by decide) B)
  have r := SigmaRationalMesh.bound w h b.le c m e
  have u := segment w h n b.le c e r s
  have z := y _ r
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le b.le
  exact obstruction u e.diff n (show i+d≤2*width L+1 by omega)
    (enough p v z x) ((Nat.le_self_pow g.ne' _).trans z) le_rfl

#print axioms shorter
end
end SigmaRationalReturn

/-! For all long enough runs one list meets every integral two-transition prefix, with a threshold independent of its coefficients. -/

namespace SigmaRationalReturn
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
open SigmaLongPaths (invLine inverse)
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)
open SigmaRationalMesh (chart node step Paired)
open SigmaSafeSamples (bad bad_card realPoly)
open SigmaShifts (charts)
open SigmaTurning (pick)
open SigmaTranslated (Match)
open SigmaShortStart (grow drop_two Avoids Trail)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}
variable {δ η : ℚ}

lemma impossible (n : 23≤ N) (v : B≤ N) (u : Strong N B D₀) (p : Limit B k)
    (w : Run N (K+2) Q₀ A₀) (a : Avoids (K+2) Q₀ A₀ D₀)
    (e : Trail B 2 Z L t Q₀ A₀) (l : B≤ K^k) : False := by
  obtain ⟨Y,j⟩ := grow n u.uniform w a e (by omega : 2≤ K+2) le_rfl
  apply p N K _ L t v l (drop_two j.chain)
  · intro i r
    exact (j.fits.sample w le_rfl) (i+2) (by omega)
  intro i r
  have q : i+2≤ K+2 := by omega
  exact near u j.chain (by omega : 2≤ i+2) q (by omega) (w.row _ q)
    (j.fits _ q) (a _ (by omega) q)

theorem hit (n : 23≤ N) (b : 2≤ B) (v : B≤ N) (p : Limit B k) (y : EntryBound N B) :
    ∃ D : Finset (ℕ × ℕ),D.card≤ B^327 ∧
      ∀ K,B≤ K^k → ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ →
      ∀ Z L t,Trail B 2 Z L t Q₀ A₀ →
        ∃ i,2≤ i ∧ i≤ K+2 ∧ (Q₀ i,A₀ i)∈D := by
  obtain ⟨D,c,u⟩ := all_charts b v y
  refine ⟨D,c,?_⟩
  intro K h Q₀ A₀ w Z L t e
  by_contra! a
  exact impossible n v u p w a e h

#print axioms impossible
#print axioms hit
end
end SigmaRationalReturn
