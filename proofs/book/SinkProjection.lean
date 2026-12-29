import RowMatch

/-! # Projecting a witness back through an arbitrary walk in a sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x w y z : V} {K : Holds V} {T W : Finset V}
    {F J : SimpleGraph V}

def Seen (G : SimpleGraph V) (X : Finset V) (v : V) :=
  ∃ J W, Witness G X J W ∧ v ∈ W

/-- All releases are allowed. Only the fixed vertices have to occur
in old witnesses, which can be different for different vertices. -/
structure Projection (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Sides V)
    (b : Bool) (p : V → V) : Prop where
  inj : Set.InjOn p (↑(t b) : Set V)
  maps : ∀ v ∈ t b, p v ∈ s b
  pins : ∀ v ∈ t b, v ∈ s b → p v = v
  same : fixed G t b = fixed G s b
  fixed_iff : ∀ v ∈ t b, p v ∈ fixed G s b ↔ v ∈ fixed G t b
  edge : ∀ v ∈ t b, (v ∈ fixed G t b → Seen G (s b) v) →
    ∀ u ∈ t b, (u ∈ fixed G t b → Seen G (s b) u) → G.Adj v u → G.Adj (p v) (p u)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

private theorem Trial.preserves (tr : P.Trial G r K s b x w)
    (ys : y ∈ s b) (ne : y ≠ x) (old : y ∈ fixed G s b → Seen G (s b) y)
    (wy : G.Adj w y) : G.Adj x y := by
  classical
  by_cases ry : Release G (s b) y
  · have cs := tr.cur.1.1
    have q := tr.rel.face m cs.1
    have eq := (cs.1 b).1.opp_coincide m.degree_le ys ry.2 q.sub q.four tr.hit wy.symm
    apply release_sees m sel cs tr.rel y _ ne
    rw [eq]
    exact mem_carrier.mpr (.inr fun _ k => (mem_anchors.mp k).2)
  obtain ⟨J,W,j,k⟩ := old (mem_filter.mpr ⟨ys,ry⟩)
  exact tr.sees m sel j k ne wy

theorem sink_projection (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) :
    ∃ p, Projection G s t b p := by
  classical
  obtain ⟨p,inj,h⟩ := match_positions sel m sink path
  have same := fixed_eq m sel sink path
  have pin (v) (vt : v ∈ t b) (vs : v ∈ s b) := ((h _ vt).resolve_right (fun k => k.1 vs)).1
  have move {v} (vt : v ∈ t b) (vo : v ∉ s b) :=
    ((h _ vt).resolve_left (fun k => vo k.2)).2
  have maps (v) (vt : v ∈ t b) : p v ∈ s b := by
    by_cases vs : v ∈ s b
    · rwa [pin v vt vs]
    exact (move vt vs).1
  have fix (v) (vt : v ∈ t b) : p v ∈ fixed G s b ↔ v ∈ fixed G t b := by
    by_cases vs : v ∈ s b
    · rw [pin v vt vs,same]
    obtain ⟨ps,_,D,a⟩ := move vt vs
    rw [same]
    exact ⟨fun k => ((mem_filter.mp k).2 (a.release _ (by simp) ps)).elim,
      fun k => (vs (mem_filter.mp k).1).elim⟩
  have one {v u} (vt : v ∈ t b) (vo : v ∉ s b) (ut : u ∈ t b) (us : u ∈ s b)
      (seen : u ∈ fixed G t b → Seen G (s b) u) (vu : G.Adj v u) : G.Adj (p v) (p u) := by
    obtain ⟨ps,pt,D,d⟩ := move vt vo
    have away := ((d.cur.1.1.1 b).2 v).resolve_left vo
    have tr := d.trial m sel (by simp : p v ∈ {v,p v}) ps (mem_insert_self ..) away
    rw [pin u ut us]
    exact tr.preserves m sel us (fun e => pt (e ▸ ut)) (fun k => seen (same.ge k)) vu
  refine ⟨p,inj,maps,pin,same,fix,?_⟩
  intro v vt a u ut c vu
  by_cases vs : v ∈ s b
  · by_cases us : u ∈ s b
    · rwa [pin v vt vs,pin u ut us]
    exact (one ut us vt vs a vu.symm).symm
  by_cases us : u ∈ s b
  · exact one vt vs ut us c vu
  obtain ⟨pv,_,D,d⟩ := move vt vs
  obtain ⟨pu,_,E,e⟩ := move ut us
  have l := d.along m sel path
  have r' := e.along m sel path
  have dv := mem_insert_self v ({p v} : Finset V)
  have eu := mem_insert_self u ({p u} : Finset V)
  have eq : D = E := by
    rw [(l.support sel m dv).2.2 vt,(r'.support sel m eu).2.2 ut,
      sel.separated.common t l.cur b v u (l.release _ dv vt) (r'.release _ eu ut) vu]
  have pd := d.support sel m (by simp : p v ∈ {v,p v})
  have pe := e.support sel m (by simp : p u ∈ {u,p u})
  exact pd.2.1 _ (eq.ge pe.1) (fun k => vu.ne (inj vt ut k.symm))

omit m sel in
theorem Projection.pull {p : V → V} (q : Projection G s t b p)
    (f : Witness G (t b) F T)
    (seen : ∀ v ∈ T, v ∈ fixed G t b → Seen G (s b) v) :
    ∃ J W, Witness G (s b) J W ∧ W ⊆ T.image p ∧ W.card ≤ T.card ∧
      W ∩ fixed G s b ⊆ T ∩ fixed G t b := by
  classical
  have bad : ¬ ColOn G (T.image p) 4 := by
    rintro ⟨c,h,k⟩
    apply f.critical.bad
    exact ⟨c ∘ p,fun v hv => h _ (mem_image_of_mem p hv),
      fun v hv u hu e => k _ (mem_image_of_mem p hv) _ (mem_image_of_mem p hu)
        (q.edge _ (f.sub hv) (seen v hv) _ (f.sub hu) (seen u hu) (f.edges e))⟩
  obtain ⟨W,sub,J,le,crit,_⟩ := exists_criticalOn bad
  refine ⟨J,W,⟨?_,le,crit⟩,sub,(card_le_card sub).trans card_image_le,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (sub hv)
    exact q.maps _ (f.sub hu)
  intro v hv
  obtain ⟨vw,vf⟩ := mem_inter.mp hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (sub vw)
  have ut := f.sub hu
  have uf := (q.fixed_iff _ ut).mp vf
  have eq := q.pins u ut (mem_filter.mp (q.same.le uf)).1
  rw [eq]
  exact mem_inter.mpr ⟨hu,uf⟩

#print axioms sink_projection
#print axioms Projection.pull
end ThreeEdges.Support.Policy
