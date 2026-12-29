import BlankCore
import SinkDegrees

/-! # One coloured set tests every move at every blank -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {K : Holds V} {Y W : Finset V} {x w : V}

/-- Optimise over the positions in a sink. -/
structure BestPaint (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (Y : Finset V) : Prop where
  cur : (P.chosen G r).current K s
  sink : Sink (P.Move G r K b) s
  sub : Y ⊆ s b
  paint : ColOn G Y 4
  best : ∀ t, ReflTransGen (P.Move G r K b) s t → ∀ Z ⊆ t b, ColOn G Z 4 → Z.card ≤ Y.card
  tie : ∀ Z ⊆ s b, ColOn G Z 4 → Z.card = Y.card →
    (Z ∩ fixed G s b).card ≤ (Y ∩ fixed G s b).card

theorem best_paint (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s) :
    ∃ t Y, ReflTransGen (P.Move G r K b) s t ∧ P.BestPaint G r K t b Y := by
  classical
  let L := (univ : Finset (Sides V × Finset V)).filter fun p =>
    (P.chosen G r).current K p.1 ∧ ReflTransGen (P.Move G r K b) s p.1 ∧ p.2 ⊆ p.1 b ∧ ColOn G p.2 4
  have start : (s,∅) ∈ L := mem_filter.mpr
    ⟨mem_univ _,cur,.refl,empty_subset _,fun _ => 0,by simp,by simp⟩
  obtain ⟨⟨t,U⟩,h,large⟩ := exists_max_image L (fun p => p.2.card) ⟨_,start⟩
  obtain ⟨ct,path,sub,col⟩ := (mem_filter.mp h).2
  let M := (t b).powerset.filter fun Z => ColOn G Z 4 ∧ Z.card = U.card
  obtain ⟨Y,k,tie⟩ := exists_max_image M (fun Z => (Z ∩ fixed G t b).card)
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr sub,col,rfl⟩⟩
  obtain ⟨m,p,e⟩ := mem_filter.mp k
  refine ⟨t,Y,path,ct,sink_again sink path,mem_powerset.mp m,p,?_,?_⟩
  · intro u reach Z zu z
    have cu : (P.chosen G r).current K u := by
      cases reach with
      | refl => exact ct
      | tail _ step =>
        obtain ⟨_,_,_,_,_,_,rfl,next⟩ := step
        exact next
    rw [e]
    exact large (u,Z) (mem_filter.mpr ⟨mem_univ _,cu,path.trans reach,zu,z⟩)
  exact fun Z z col eq => tie _ (mem_filter.mpr ⟨mem_powerset.mpr z,col,eq.trans e⟩)

namespace BestPaint
variable (p : P.BestPaint G r K s b Y) (blank : x ∈ s b \ Y)
include p blank

omit blank in
private theorem blocked (ws : w ∈ t b) (next : ReflTransGen (P.Move G r K b) s t)
    (sub : Y ⊆ t b) (out : w ∉ Y) :
    ¬ ColOn G (insert w Y) 4 := by
  intro paint
  have le := p.best t next _ (insert_subset ws sub) paint
  rw [card_insert_of_notMem out] at le
  omega

theorem original : ¬ ColOn G (insert x Y) 4 :=
  p.blocked (mem_sdiff.mp blank).1 .refl p.sub (mem_sdiff.mp blank).2

theorem swap (out : w ∉ s b) (step : P.Move G r K b s (exchange s b x w)) : ¬ ColOn G (insert w Y) 4 := by
  have sub : Y ⊆ (s b).erase x := fun v h =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp blank).2 (e ▸ h),p.sub h⟩
  exact p.blocked (by simp [exchange]) (.single step) (by simp only [exchange,↓reduceIte]; exact sub.trans (subset_insert w _))
    (fun h => out (p.sub h))

/-- Any release to which we can transfer the blank gives another optimum.
In particular the original blank cannot have been fixed. -/
theorem transfer {v : V} (place : v ∈ places G (insert x Y)) (rel : Release G (s b) v) :
    Release G (s b) x ∧ P.BestPaint G r K s b ((insert x Y).erase v) := by
  classical
  let Z := (insert x Y).erase v
  have vs : v ∈ insert x Y := (mem_filter.mp place).1
  have col : ColOn G Z 4 := (mem_filter.mp place).2
  have sub : Z ⊆ s b := (erase_subset ..).trans (insert_subset (mem_sdiff.mp blank).1 p.sub)
  have size : Z.card = Y.card := by
    unfold Z
    rw [card_erase_of_mem vs,card_insert_of_notMem (mem_sdiff.mp blank).2]
    omega
  have off : v ∉ fixed G s b := fun h => (mem_filter.mp h).2 rel
  have incl : Y ∩ fixed G s b ⊆ Z ∩ fixed G s b := fun i hi =>
    mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => off (e ▸ (mem_inter.mp hi).2),
      mem_insert_of_mem (mem_inter.mp hi).1⟩,(mem_inter.mp hi).2⟩
  have eq := eq_of_subset_of_card_le incl (p.tie _ sub col size)
  refine ⟨?_,p.cur,p.sink,sub,col,?_,?_⟩
  · by_contra no
    have xf : x ∈ fixed G s b := mem_filter.mpr ⟨(mem_sdiff.mp blank).1,no⟩
    exact (mem_sdiff.mp blank).2 (mem_inter.mp (eq.ge (mem_inter.mpr
      ⟨mem_erase.mpr ⟨fun e => off (e ▸ xf),mem_insert_self ..⟩,xf⟩))).1
  · exact fun t h D dt ok => (p.best t h D dt ok).trans size.ge
  exact fun D ds ok k => (p.tie D ds ok (k.trans size)).trans (card_le_card incl)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

/-- Try the palette test at a high, or put the blank on any of
three members of one low four, at the same optimum. -/
theorem locate {J : SimpleGraph V} [DecidableRel J.Adj]
    (j : Witness G (s b) J W) (sub : W ⊆ insert x Y) :
    let U := insert x Y
    Release G (s b) x ∧
    ((∃ v ∈ W, HighAt J W v ∧ P.BestPaint G r K s b (U.erase v)) ∨
      ∃ Q ⊆ W, Q.card = 4 ∧ CliqueOn J Q ∧ Q ⊆ lowPart J 4 W ∧
        ∃ z ∈ Q, ∀ v ∈ Q.erase z, Release G (s b) v ∧ degIn G U v = 5 ∧
          P.BestPaint G r K s b (U.erase v)) := by
  classical
  intro U
  have place : x ∈ places G U := mem_filter.mpr ⟨mem_insert_self ..,by
    simpa [U,(mem_sdiff.mp blank).2] using p.paint⟩
  have us : U ⊆ s b := insert_subset (mem_sdiff.mp blank).1 p.sub
  rcases high_or_four m sel p.cur j sub us place with ⟨v,h,k⟩ | ⟨Q,q,n,cl,l,z,hz,r⟩
  · have rel : Release G (s b) v :=
      ⟨j.sub k.1,(j.saturated (p.cur.1.1.1 b).1 (m.degree_le _) k.1 k.2.ge).1⟩
    obtain ⟨rx,best⟩ := p.transfer blank h rel
    exact ⟨rx,.inl ⟨v,k.1,k,best⟩⟩
  obtain ⟨v,h⟩ := card_pos.mp (show 0 < (Q.erase z).card by rw [card_erase_of_mem hz,n]; decide)
  refine ⟨(p.transfer blank (q (mem_of_mem_erase h)) (r v h).1).1,
    .inr ⟨Q,l.trans (filter_subset ..),n,cl,l,z,hz,?_⟩⟩
  intro i hi
  exact ⟨(r i hi).1,(r i hi).2.2,(p.transfer blank (q (mem_of_mem_erase hi)) (r i hi).1).2⟩

theorem release : Release G (s b) x := by
  classical
  obtain ⟨W,sub,J,le,h,_⟩ := exists_criticalOn (p.original blank)
  have us := insert_subset (mem_sdiff.mp blank).1 p.sub
  exact (p.locate blank m sel (J := J) ⟨sub.trans us,le,h⟩ sub).1

#print axioms locate
end BestPaint
end ThreeEdges.Support.Policy
