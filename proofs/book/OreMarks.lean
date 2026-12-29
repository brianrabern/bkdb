import OreContact
import OreSlack

/-! # Which lows of a bounded Ore graph could release?

Lows induce disjoint cliques. When the highs also induce disjoint
cliques, all eligible lows belong to a single one of the low cliques.
We use the actual composition, with no preliminary reduction to low splits.
-/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3 Support.Policy
variable {V : Type} [DecidableEq V] {G F K : SimpleGraph V}
    [dec : DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel K.Adj]
    {S A R : Finset V} {v u : V}

private structure Interior (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (F : SimpleGraph V) [DecidableRel F.Adj] (A R : Finset V) : Prop where
  sub : R ⊆ A
  edge : ∀ a ∈ R, ∀ b ∈ R, G.Adj a b ↔ F.Adj a b
  high : ∀ a, HighAt F A a → a ∈ R ∧ HighAt G S a
  low : ∀ a ∈ R, a ∈ lowPart G 4 S → a ∈ lowPart F 4 A

namespace Interior
variable (r : Interior G S F A R)
include r
omit [DecidableEq V] in
private theorem cluster (cl : HighClusters G S) : HighClusters F A := by
  intro a b x ha hb hx ne ax bx
  obtain ⟨ar,ag⟩ := r.high _ ha
  obtain ⟨br,bg⟩ := r.high _ hb
  obtain ⟨xr,xg⟩ := r.high _ hx
  exact (r.edge _ ar _ br).mp (cl a b x ag bg xg ne
    ((r.edge _ ar _ xr).mpr ax) ((r.edge _ br _ xr).mpr bx))

omit [DecidableEq V] in
private theorem eligible (vr : v ∈ R) (e : Eligible G S v) : Eligible F A v := by
  refine ⟨r.low _ vr e.low,?_,?_⟩
  · intro a b ha hb va ab
    obtain ⟨ar,ag⟩ := r.high _ ha
    obtain ⟨br,bg⟩ := r.high _ hb
    exact (r.edge _ vr _ br).mp (e.closed a b ag bg
      ((r.edge _ vr _ ar).mpr va) ((r.edge _ ar _ br).mpr ab))
  intro a b ha hb ne va vb
  obtain ⟨ar,ag⟩ := r.high _ ha
  obtain ⟨br,bg⟩ := r.high _ hb
  exact (r.edge _ ar _ br).mp (e.together a b ag bg ne
    ((r.edge _ vr _ ar).mpr va) ((r.edge _ vr _ br).mpr vb))
end Interior

def OreMarks (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (∀ a b c, a ∈ lowPart G 4 S → b ∈ lowPart G 4 S → c ∈ lowPart G 4 S →
    a ≠ c → G.Adj a b → G.Adj b c → G.Adj a c) ∧
  (∀ a b, Eligible G S a → Eligible G S b → a ≠ b → G.Adj a b)

theorem marks (o : FiveOreOn G S) (cap : ∀ a ∈ S, degIn G S a ≤ 5)
    (cl : HighClusters G S) : OreMarks G S := by
  classical
  revert dec
  induction o with
  | five _ cq =>
    intro inst _ _
    exact ⟨fun _ _ _ a _ c ne _ _ => cq _ (mem_filter.mp a).1 _ (mem_filter.mp c).1 ne,
      fun _ _ a b ne => cq _ (mem_filter.mp a.low).1 _ (mem_filter.mp b.low).1 ne⟩
  | @join G S F A K B x y j e s left right =>
    intro inst cap cl
    have zero := zero_budget_iff.mpr cap
    have le := j.budget_monotone e s
    have eq : budget G S = budget F A + budget K (insert x B) := by omega
    obtain ⟨fx,fy,kx,_,_,dx,dy⟩ := j.zero_growth e s eq
    have ca := zero_budget_iff.mp (show budget F A = 0 by omega)
    have cb := zero_budget_iff.mp (show budget K (insert x B) = 0 by omega)
    let R := (A.erase x).erase y
    have rr {a} : a ∈ R ↔ a ∈ A ∧ a ≠ x ∧ a ≠ y := by simp [R]; tauto
    have bs : B ⊆ S := j.support.symm ▸ subset_union_right
    have hx : HighAt G S x := ⟨j.edge_sub j.hx,dx⟩
    have hy : HighAt G S y := ⟨j.edge_sub j.hy,dy⟩
    have ra : Interior G S F A R := by
      refine ⟨fun _ h => (rr.mp h).1,fun _ h _ k =>
        j.edge_adj (rr.mp h).1 (rr.mp k).1 (rr.mp h).2.1 (rr.mp h).2.2,?_,?_⟩
      · rintro a ⟨aa,ad⟩
        have ax : a ≠ x := by rintro rfl; omega
        have ay : a ≠ y := by rintro rfl; omega
        exact ⟨rr.mpr ⟨aa,ax,ay⟩,j.edge_sub aa,(j.deg_edge_interior aa ax ay).trans ad⟩
      intro a h k
      obtain ⟨aa,ax,ay⟩ := rr.mp h
      exact mem_filter.mpr ⟨aa,(j.deg_edge_interior aa ax ay).symm.trans (mem_filter.mp k).2⟩
    have rb : Interior G S K (insert x B) B := by
      refine ⟨subset_insert ..,fun a h b k => (j.interior a h b k).symm,?_,fun a h k =>
        mem_filter.mpr ⟨mem_insert_of_mem h,(j.deg_split_interior h).symm.trans (mem_filter.mp k).2⟩⟩
      rintro a ⟨ai,ad⟩
      have ab := (mem_insert.mp ai).resolve_left (by rintro rfl; omega)
      exact ⟨ab,bs ab,(j.deg_split_interior ab).trans ad⟩
    have ml := left ca (ra.cluster cl)
    have mr := right cb (rb.cluster cl)
    have cases {a} (al : a ∈ lowPart G 4 S) : a ∈ R ∨ a ∈ B := by
      obtain ⟨as',ad⟩ := mem_filter.mp al
      exact (mem_union.mp (j.support.le as')).imp_left fun aa =>
        rr.mpr ⟨aa,by rintro rfl; omega,by rintro rfl; omega⟩
    have far {a b} (ar : a ∈ R) (bb : b ∈ B) (ab : G.Adj a b) : False := by
      obtain ⟨aa,ax,ay⟩ := rr.mp ar
      exact (j.boundary _ aa _ bb ab).elim ax ay
    constructor
    · intro a b c al bl ll ne ab bc
      rcases cases bl with br | bb
      · have ar := (cases al).resolve_right (fun k => far br k ab.symm)
        have cr := (cases ll).resolve_right (fun k => far br k bc)
        exact (ra.edge _ ar _ cr).mpr (ml.1 _ _ _ (ra.low _ ar al) (ra.low _ br bl)
          (ra.low _ cr ll) ne ((ra.edge _ ar _ br).mp ab) ((ra.edge _ br _ cr).mp bc))
      have ai := (cases al).resolve_left (fun k => far k bb ab)
      have ci := (cases ll).resolve_left (fun k => far k bb bc.symm)
      exact (rb.edge _ ai _ ci).mpr (mr.1 _ _ _ (rb.low _ ai al) (rb.low _ bb bl)
        (rb.low _ ci ll) ne ((rb.edge _ ai _ bb).mp ab) ((rb.edge _ bb _ ci).mp bc))
    -- If the edge child is a five, no low on that side can be marked.
    -- Otherwise each tip already sees an old high. No high can then
    -- touch either tip across the join, so the split child is a five.
    rcases ore_contact e ca with ⟨_,cq⟩ | hit
    · have outside {a} (h : Eligible G S a) : a ∈ B := by
        apply (cases h.low).resolve_left
        intro ar
        obtain ⟨aa,ax,ay⟩ := rr.mp ar
        exact j.missing (h.together _ _ hx hy j.ne
          ((j.edge_adj aa j.hx ax ay).mpr (cq _ aa _ j.hx ax))
          ((j.edge_adj aa j.hy ax ay).mpr (cq _ aa _ j.hy ay)))
      intro a b h k ne
      have i := outside h
      have l := outside k
      exact (rb.edge _ i _ l).mpr (mr.2 _ _ (rb.eligible i h) (rb.eligible l k) ne)
    obtain ⟨p,hp,xp⟩ := hit x (mem_filter.mpr ⟨j.hx,fx⟩)
    obtain ⟨q,hq,yq⟩ := hit y (mem_filter.mpr ⟨j.hy,fy⟩)
    obtain ⟨pr,pg⟩ := ra.high _ hp
    obtain ⟨qr,qg⟩ := ra.high _ hq
    have px := (j.edge_adj hp.1 j.hx (rr.mp pr).2.1 (rr.mp pr).2.2).mpr xp.symm
    have qy := (j.edge_adj hq.1 j.hy (rr.mp qr).2.1 (rr.mp qr).2.2).mpr yq.symm
    have split : CliqueOn K (insert x B) := by
      rcases ore_contact s cb with h | more
      · exact h.2
      obtain ⟨a,ha,xa⟩ := more x (mem_filter.mpr ⟨mem_insert_self ..,kx⟩)
      obtain ⟨ab,ag⟩ := rb.high _ ha
      rcases (j.split _ ab).mp xa with i | i
      · exact (far pr ab (cl _ _ _ pg ag hx
          (fun e => Finset.disjoint_left.mp j.disjoint hp.1 (e.symm ▸ ab)) px i.symm)).elim
      exact (far qr ab (cl _ _ _ qg ag hy
        (fun e => Finset.disjoint_left.mp j.disjoint hq.1 (e.symm ▸ ab)) qy i.symm)).elim
    have outside {a} (h : Eligible G S a) : a ∈ R := by
      apply (cases h.low).resolve_right
      intro ab
      rcases (j.split _ ab).mp (split x (mem_insert_self ..) _ (mem_insert_of_mem ab)
        (fun e => j.x_out (e.symm ▸ ab))) with i | i
      · exact far pr ab (h.closed _ _ hx pg i.symm px.symm).symm
      exact far qr ab (h.closed _ _ hy qg i.symm qy.symm).symm
    intro a b h k ne
    have i := outside h
    have l := outside k
    exact (ra.edge _ i _ l).mpr (ml.2 _ _ (ra.eligible i h) (ra.eligible l k) ne)

end ThreeEdges.TwoExits
