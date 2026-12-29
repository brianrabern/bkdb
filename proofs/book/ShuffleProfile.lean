import SinkCores

/-! # Comparing positions without any reachability hypothesis -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

/-- Vertices on the working side without even a singleton domain.
This includes, but need not equal, the fixed set. -/
noncomputable def locked (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) : Finset V := by
  classical
  exact (s b).filter fun x => ¬ ∃ D, P.Domain G r K b D {x} s

/-- Static data. Equality makes no reference to moves or to witnesses. -/
noncomputable def profile (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) :=
  (fixed G s b, P.locked G r K s b, fun i : Bool → Key V =>
    ((s b).filter fun v => P.records G r v = i).card)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

theorem profile_constant (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) :
    P.profile G r K s b = P.profile G r K t b := by
  classical
  have sub {u v : Sides V} (a : Sink (P.Move G r K b) u)
      (h : ReflTransGen (P.Move G r K b) u v) :
      P.locked G r K u b ⊆ P.locked G r K v b := by
    intro x k
    obtain ⟨xu,no⟩ := mem_filter.mp k
    refine mem_filter.mpr ⟨by_contra fun out => no (moved_domain sel m a h xu out),?_⟩
    rintro ⟨D,d⟩
    exact no ⟨D,d.along m sel (a _ h)⟩
  exact Prod.ext (fixed_eq m sel sink path).symm (Prod.ext
    (Subset.antisymm (sub sink path) (sub (sink_again sink path) (sink _ path)))
    (funext (record_count sel path)))

omit m sel in
private theorem unlock (same : P.locked G r K s b = P.locked G r K t b)
    (i : V) (h : i ∈ s b) (k : i ∉ t b) : ∃ D, P.Domain G r K b D {i} s := by
  classical
  by_contra no
  exact k (mem_filter.mp (same.le (mem_filter.mpr ⟨h,no⟩))).1

/-- For an unexposed set of fixed vertices, every graph in this
profile maps into the present graph. Two positions may belong to
different communicating classes. -/
theorem static_map (eq : P.profile G r K s b = P.profile G r K t b)
    (df : D ⊆ fixed G s b) (safe : ∀ z ∈ D, ¬ P.Exposed G r K s b z) :
    ∃ p : V → V, Set.InjOn p (↑(t b) : Set V) ∧
      (∀ i ∈ t b, i ∈ s b → p i = i) ∧
      (∀ i ∈ slice G t b D, p i ∈ slice G s b D) ∧
      ∀ i ∈ slice G t b D, ∀ j ∈ slice G t b D, G.Adj i j → G.Adj (p i) (p j) := by
  classical
  unfold profile at eq
  obtain ⟨fix,eq'⟩ := Prod.mk.inj eq
  obtain ⟨same,counts⟩ := Prod.mk.inj eq'
  obtain ⟨p,inj,h⟩ := match_by_records sel (fun i => congrFun counts i)
    (unlock same) (unlock same.symm)
  have sub : slice G t b D ⊆ t b :=
    union_subset sdiff_subset ((df.trans fix.le).trans (filter_subset ..))
  have pin (v) (vt : v ∈ t b) (vs : v ∈ s b) := ((h _ vt).resolve_right (fun k => k.1 vs)).1
  have move {v} (vt : v ∈ t b) (vo : v ∉ s b) := ((h _ vt).resolve_left (fun k => vo k.2)).2
  have one {v u} (vt : v ∈ t b) (vo : v ∉ s b)
      (uh : u ∈ slice G t b D) (us : u ∈ s b) (vu : G.Adj v u) : G.Adj (p v) (p u) := by
    obtain ⟨ps,pt,L,d⟩ := move vt vo
    have tr := d.trial m sel (by simp : p v ∈ {v,p v}) ps (mem_insert_self ..)
      (((d.cur.1.1.1 b).2 v).resolve_left vo)
    rw [pin u (sub uh) us]
    rcases mem_union.mp uh with k|k
    · have ru : Release G (s b) u := by_contra fun bad =>
        (mem_sdiff.mp k).2 (fix.le (mem_filter.mpr ⟨us,bad⟩))
      have cs := tr.cur.1.1
      have face := tr.rel.face m cs.1
      have e := (cs.1 b).1.opp_coincide m.degree_le us ru.2 face.sub face.four tr.hit vu.symm
      apply release_sees m sel cs tr.rel u _ (fun l => pt (l ▸ sub uh))
      rw [e]
      exact mem_carrier.mpr (.inr fun _ a => (mem_anchors.mp a).2)
    exact by_contra fun miss => safe _ k ⟨p v,v,tr,vu,miss⟩
  refine ⟨p,inj,pin,?_,?_⟩
  · intro v k
    have vt := sub k
    rcases h v vt with ⟨a,vs⟩|⟨_,ps,_,L,d⟩
    · rw [a]
      rcases mem_union.mp k with l|l
      · exact mem_union_left _ (mem_sdiff.mpr ⟨vs,fun f => (mem_sdiff.mp l).2 (fix.le f)⟩)
      exact mem_union_right _ l
    exact mem_union_left _ (mem_sdiff.mpr ⟨ps,fun f =>
      (mem_filter.mp f).2 (d.release _ (by simp) ps)⟩)
  intro v vh u uh vu
  have vt := sub vh
  have ut := sub uh
  by_cases vs : v ∈ s b
  · by_cases us : u ∈ s b
    · rwa [pin v vt vs,pin u ut us]
    exact (one ut us vh vs vu.symm).symm
  by_cases us : u ∈ s b
  · exact one vt vs uh us vu
  obtain ⟨pv,_,L,d⟩ := move vt vs
  obtain ⟨pu,_,E,e⟩ := move ut us
  -- Both entrants release at t. Thus they read the same carrier there.
  have transfer {v} {L : Finset V} (vt : v ∈ t b) (vs : v ∉ s b)
      (d : P.Domain G r K b L {v,p v} s) : P.Domain G r K b L {v} t := by
    obtain ⟨_,a⟩ := unlock same.symm _ vt vs
    have k := d.restrict (show ({v} : Finset V) ⊆ {v,p v} by simp)
    exact ⟨a.cur,k.roster,k.loose,a.release⟩
  have l := transfer vt vs d
  have c := transfer ut us e
  have vd := mem_singleton_self v
  have ud := mem_singleton_self u
  have common : L = E := by
    rw [(l.support sel m vd).2.2 vt,(c.support sel m ud).2.2 ut,
      sel.separated.common t l.cur b v u (l.release _ vd vt) (c.release _ ud ut) vu]
  have pd := d.support sel m (by simp : p v ∈ {v,p v})
  have pe := e.support sel m (by simp : p u ∈ {u,p u})
  exact pd.2.1 _ (common.ge pe.1) (fun k => vu.ne (inj vt ut k.symm))

#print axioms profile_constant
#print axioms static_map
end ThreeEdges.Support.Policy
