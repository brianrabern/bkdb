import Eight.Low

/-! # Possible highs come in triples -/
open Finset
open BK9.K6Free (markSet self_mem_markSet)
namespace BK9.Eight.World
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {s : State V} {x y t : V} (w : World G U)

noncomputable def M : Finset V := by
  classical
  exact univ.filter fun v => ∃ s, w.Valid s ∧ High G U s.1 s.2 v

theorem memM : x ∈ w.M ↔ ∃ s, w.Valid s ∧ High G U s.1 s.2 x := by
  classical
  simp [M]

theorem possible (hs : w.Valid s) (hx : High G U s.1 s.2 x) : x ∈ w.M :=
  w.memM.mpr ⟨s,hs,hx⟩

theorem refM (hx : x ∈ w.M) : x ∈ w.ref.2 := by
  obtain ⟨_,hs,h⟩ := w.memM.mp hx
  exact w.inRef hs h

theorem loc (hs : w.Valid s) (hx : x ∈ w.M) : x ∈ s.1 ∨ x ∈ s.2 := by
  obtain ⟨_,a,b⟩ := w.memM.mp hx
  apply mem_union.mp
  rw [(w.part hs).2,← (w.part a).2]
  exact mem_union_left _ b.1

def D (x : V) := markSet G w.ref.2 x

theorem refTri (hs : w.Valid s) (hx : High G U s.1 s.2 x) :
    Tri G (w.D x) w.ref.2 ∧ w.D x ⊆ markSet G s.2 x := by
  obtain ⟨z,hz,_,tr⟩ := w.track hs hx .refl
  obtain ⟨_,a⟩ := w.active
  have xz : x ≠ z := fun e => disjoint_left.mp a.partition.1 hz (e ▸ w.inRef hs hx)
  have i := mem_erase.mpr ⟨xz,(self_mem_markSet (G := G) (R := s.2) (y := x))⟩
  have eq : w.D x = (markSet G s.2 x).erase z := by
    ext v
    constructor
    · intro j
      rcases mem_insert.mp j with rfl|h
      · exact i
      obtain ⟨m,n⟩ := mem_anchors.mp h
      exact tr.2.2.2 _ i _ m n
    · intro j
      by_cases e : x = v
      · exact mem_insert.mpr (.inl e.symm)
      exact mem_insert_of_mem (mem_anchors.mpr ⟨tr.1 j,tr.2.2.1 i j e⟩)
  rw [eq]
  exact ⟨tr,erase_subset _ _⟩

theorem triple (hx : x ∈ w.M) : Tri G (w.D x) w.ref.2 ∧ w.D x ⊆ w.M := by
  obtain ⟨s,hs,h⟩ := w.memM.mp hx
  obtain ⟨tr,sub⟩ := w.refTri hs h
  refine ⟨tr,fun p hp => ?_⟩
  by_cases e : p = x
  · exact e.symm ▸ hx
  exact w.possible (s := move s x p)
    (hs.tail ⟨x,p,h,w.permitted hs h (sub hp) e,w.inRef hs h,tr.1 hp,rfl⟩)
    (Step.high w.crit w.deg w.free h (sub hp))

theorem separate (hs : w.Valid s) (hx : x ∈ w.M) (xj : x ∈ s.1)
    (hy : y ∈ w.D x) (yj : y ∈ s.1) : x = y := by
  obtain ⟨a,ha,h⟩ := w.memM.mp hx
  obtain ⟨z,_,_,tr⟩ := w.track ha h (w.info hs).1
  have unique : ∀ u ∈ markSet G a.2 x, u ∈ s.1 → u = z :=
    fun _ m j => by_contra fun n => disjoint_left.mp (w.part hs).1 j (tr.1 (mem_erase.mpr ⟨n,m⟩))
  exact (unique _ self_mem_markSet xj).trans (unique _ ((w.refTri ha h).2 hy) yj).symm

theorem supply (s : State V) (hs : w.Valid s) : (w.M ∩ s.1).card * 3 ≤ w.M.card := by
  have dis : Set.PairwiseDisjoint (↑(w.M ∩ s.1) : Set V) w.D := by
    intro a ha b hb ne
    obtain ⟨a1,a2⟩ := mem_inter.mp ha
    obtain ⟨b1,b2⟩ := mem_inter.mp hb
    refine disjoint_left.mpr fun i j k => ?_
    have eq := (w.triple a1).1.eq (w.triple b1).1 j k
    exact ne (w.separate hs a1 a2 (by rw [eq]; exact self_mem_markSet) b2)
  have l := card_le_card (show (w.M ∩ s.1).biUnion w.D ⊆ w.M from
    biUnion_subset.mpr fun _ h => (w.triple (mem_inter.mp h).1).2)
  rw [card_biUnion dis] at l
  simpa using (calc
    ∑ _i ∈ w.M ∩ s.1, 3 = ∑ i ∈ w.M ∩ s.1, (w.D i).card :=
      sum_congr rfl fun _ hi => (w.triple (mem_inter.mp hi).1).1.2.1.symm
    _ ≤ w.M.card := l)

noncomputable def L := w.B.filter fun t => degIn G w.B t = 2 ∧ ∃ x ∈ w.M, G.Adj t x

theorem memL : t ∈ w.L ↔ t ∈ w.B ∧ degIn G w.B t = 2 ∧ ∃ x ∈ w.M, G.Adj t x :=
  mem_filter

theorem mates {T : Finset V} (hs : w.Valid s) (hx : High G U s.1 s.2 x)
    (o : w.View s x y T) (ht : t ∈ T) :
    anchors G s.1 t = insert x (insert y (T.erase t)) ∧ anchors G w.B t = T.erase t := by
  have xt := (o.both t ht).1
  have yt := (o.both t ht).2
  have small := o.low t (mem_anchors.mpr ⟨w.base hs (o.sub ht),xt.symm⟩)
  have nx : x ∉ w.B := fun i => w.outside i (w.inRef hs hx)
  have ny : y ∉ w.B := fun i => w.outside i (w.inRef hs o.other)
  have sub : T.erase t ⊆ anchors G w.B t := by
    intro i hi
    obtain ⟨n,m⟩ := mem_erase.mp hi
    exact mem_anchors.mpr ⟨o.sub m,o.clique ht m n.symm⟩
  have eq : insert x (insert y (T.erase t)) = anchors G s.1 t := by
    apply eq_of_subset_of_card_le
    · intro i hi
      rcases mem_insert.mp hi with rfl|j
      · exact mem_anchors.mpr ⟨hx.1,xt⟩
      rcases mem_insert.mp j with rfl|k
      · exact mem_anchors.mpr ⟨o.other.1,yt⟩
      obtain ⟨m,n⟩ := mem_anchors.mp (sub k)
      exact mem_anchors.mpr ⟨w.base hs m,n⟩
    · have l : x ∉ insert y (T.erase t) := fun i => nx
        (o.sub (mem_erase.mp ((mem_insert.mp i).resolve_left o.ne)).2)
      have r : y ∉ T.erase t := fun i => ny (o.sub (mem_erase.mp i).2)
      rw [card_insert_of_notMem l,card_insert_of_notMem r,card_erase_of_mem ht,o.card]
      exact small.2.le
  refine ⟨eq.symm,Subset.antisymm (fun i hi => ?_) sub⟩
  obtain ⟨m,n⟩ := mem_anchors.mp hi
  have a : i ∈ anchors G s.1 t := mem_anchors.mpr ⟨w.base hs m,n⟩
  rw [← eq,mem_insert,mem_insert] at a
  grind

theorem triangle {T : Finset V} (hs : w.Valid s) (hx : High G U s.1 s.2 x)
    (o : w.View s x y T) : anchors G w.L x = T := by
  ext t
  constructor
  · intro i
    obtain ⟨j,k⟩ := mem_anchors.mp i
    obtain ⟨a,b,_⟩ := w.memL.mp j
    by_contra n
    have l := o.rest t (mem_anchors.mpr ⟨w.base hs a,k⟩) n
    omega
  · intro i
    have e := (o.both t i).1
    refine mem_anchors.mpr ⟨w.memL.mpr ⟨o.sub i,?_,x,w.possible hs hx,e⟩,e.symm⟩
    rw [degIn,(w.mates hs hx o i).2,card_erase_of_mem i,o.card]

theorem three (hx : x ∈ w.M) : degIn G w.L x = 3 := by
  obtain ⟨_,hs,h⟩ := w.memM.mp hx
  obtain ⟨_,_,o⟩ := w.view hs h
  rw [degIn,w.triangle hs h o,o.card]

end BK9.Eight.World
