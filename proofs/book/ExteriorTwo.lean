import ExteriorFour
import LowPair

/-! # Two highs and two releasing lows inside each return -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D U S T R B : Finset V} {w i j z u : V}
    {J L : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel L.Adj]
    {o : P.Offer G r K s b w W}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (a : o.Erasure S D) (f : o.ReturnOn S i J T)
variable (g : o.ReturnOn S j L R) (h : Component G (S \ D) U) (off : Disjoint U W)
    (touch : ∃ v ∈ D, ∃ y ∈ U, G.Adj v y)

include m sel sink a f g h off touch

theorem ReturnOn.two_highs (diff : i ≠ j) :
    ∃ v ∈ U, HighAt J T v ∧ ∃ w ∈ U, HighAt J T w ∧ w ≠ v := by
  obtain ⟨u,k,q⟩ := (f.profile m sel sink a g h off touch diff).1
  refine ⟨u,k,q,?_⟩
  by_contra! only
  have absent := f.lone_private m sel sink a g h off diff k q only
  obtain ⟨A,B,p,bu,_⟩ := f.lone_pair m sel sink a h off k q only
  let E := U ∩ A
  have us := h.sub.trans sdiff_subset
  have mu (v) (l : v ∈ D) (e : J.Adj u v) : False :=
    absent (g.rim m sel sink a l (us k) (f.wit.edges e.symm)).1
  have da : D ⊆ A := by
    intro z l
    have zt := f.contains m sel sink a l
    have no : z ∉ U := fun t => (mem_sdiff.mp (h.sub t)).2 l
    rw [p.support] at zt
    have ni : z ≠ i := fun e => (o.sibling i f.spare).away
      (e ▸ mem_of_mem_erase (a.here (a.sub l)))
    have nu : z ≠ u := fun e => no (e.symm ▸ k)
    exact (mem_union.mp ((mem_insert.mp ((mem_insert.mp zt).resolve_left ni)).resolve_left nu)).resolve_right
      (fun y => no (bu y))
  have ld : D ⊆ lowPart J 4 T := fun v t =>
    let l := f.contains m sel sink a t
    mem_filter.mpr ⟨l,(f.full a t l).1⟩
  have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel f.spare))).cur
  have cap := capJ m cur f.wit
  have low : E ⊆ lowPart J 4 T := by
    intro z l
    obtain ⟨zu,za⟩ := mem_inter.mp l
    have zt := p.swap.rsub za
    have := cap _ zt
    have := f.wit.critical.min_degree zt
    have n : degIn J T z ≠ 5 := fun e => p.swap.y_not (only z zu ⟨zt,e⟩ ▸ za)
    exact mem_filter.mpr ⟨zt,by omega⟩
  have step (v) (l : v ∈ U) (y) (t : y ∈ A) (no : y ∉ D) (e : J.Adj v y) : y ∈ E :=
    mem_inter.mpr ⟨h.closed _ l _ (mem_sdiff.mpr
      ⟨f.rest (mem_erase.mpr ⟨fun e => p.swap.x_not (e ▸ t),p.swap.rsub t⟩),no⟩)
        (f.wit.edges e),t⟩
  exact LowShore.no_pair f.wit.critical cap p da inter_subset_right a.ne (f.connected m sel sink a)
    ld low (fun _ t => step _ (mem_inter.mp t).1)
    (fun v l e => step _ k _ l (fun t => mu _ t e) e)
    (fun _ l e => a.miss _ f.spare _ l (f.wit.edges e)) mu

theorem ReturnOn.four (diff : i ≠ j) : 4 ≤ ((U \ fixed G s b) ∩ T).card := by
  obtain ⟨v,k,q,y,l,t,n⟩ := f.two_highs m sel sink a g h off touch diff
  have cost := (f.profile m sel sink a g h off touch diff).2
  let A := (U ∩ R).filter (Outlet G s b U T J)
  have sub : insert y (insert v A) ⊆ (U \ fixed G s b) ∩ T := by
    apply insert_subset (mem_inter.mpr ⟨mem_sdiff.mpr ⟨l,f.unfixed m sel sink t⟩,t.1⟩)
    apply insert_subset (mem_inter.mpr ⟨mem_sdiff.mpr ⟨k,f.unfixed m sel sink q⟩,q.1⟩)
    intro z d
    obtain ⟨_,u,r,m,_⟩ := mem_filter.mp d
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨u,m⟩,r⟩
  have no (z) (hi : HighAt J T z) : z ∉ A := fun d => (by decide : (5:ℕ) ≠ 4)
    (hi.2.symm.trans (mem_filter.mp d).2.2.2.2.1)
  have num := card_le_card sub
  rw [card_insert_of_notMem (by simp [n,no _ t]),card_insert_of_notMem (no _ q)] at num
  exact (Nat.succ_le_succ (Nat.succ_le_succ cost)).trans num

#print axioms ReturnOn.two_highs
#print axioms ReturnOn.four
end ThreeEdges.Support.Policy.Offer
