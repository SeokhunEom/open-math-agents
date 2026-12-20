import SigmaEchoSignal
import SigmaEchoResidue

/-! A critical prime split with a stable negligible-height coefficient field forces a bounded logarithmic relation. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

theorem detect (l : Tendsto M u atTop) (g : Data u M a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D) : Signal F D x := by
  let K := localRing H y
  have incl : ∀ t : F,F.subtype t∈K := fun t => ⟨sub t.property,pass l g.py g.high (le t.property)⟩
  let _ : Algebra F K := (F.subtype.codRestrict K incl).toAlgebra
  have i : ∀ t : F,(algebraMap F K t).val=t.val := fun _ => rfl
  obtain ⟨L,_,_,_,φ,e⟩ := residue (F:=F) g.py K.subtype (fun w => w.property.2)
  let A : K := ⟨N u a,m.ma,nat_place ..⟩
  let Q : K := ⟨N u q,m.mq,nat_place ..⟩
  let R : K := ⟨N u r,m.mr,nat_place ..⟩
  let S : F := ⟨x,s⟩
  have f := d.flow i
  apply d.signal i (s:=S)
  refine force (φ:=φ) (a:=A) (q:=Q) (r:=R) f (chain g.py)
    (fun w h => unit g.py w (mt (e w).mpr h)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ((e _).mpr m.out) ((e _).mpr m.der) ?_ ?_
  · exact fun h => m.ns (congrArg Subtype.val h)
  · rw [Algebra.smul_def]
    apply Subtype.ext
    rw [Subring.coe_mul,i]
    change D (N u a)=F.subtype (-2*(1+S))*N u a
    simpa only [map_mul,map_neg,map_ofNat,map_add,map_one] using! m.da
  · exact Subtype.ext m.dq
  · rw [Algebra.smul_def]
    exact Subtype.ext m.dr
  · exact fun h => prime_nz g.pq (congrArg Subtype.val h)
  · exact fun h => prime_nz g.pr (congrArg Subtype.val h)
  · exact independent l le i (absent l g.lower (g.pq.mono fun _ h => h.pos)
      (g.pr.mono fun _ h => h.pos))
  · exact (either g.py g.pq g.pr g.dis).imp (fun h => mt (e Q).mp h) (fun h => mt (e R).mp h)
  · intro w hw n t ht
    exact no_power g.py g.high inf_le_right n (box_height l le i g.ba g.bq g.br
      (A:=A) (Q:=Q) (R:=R) rfl rfl rfl hw) ((e t).mp ht)

#print axioms detect
end
end SigmaEcho
