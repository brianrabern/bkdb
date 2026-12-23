import DensityFour
import OreProjection

/-! # Low four-cliques in a 5-Ore graph avoiding a prescribed vertex or clique -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G F K : SimpleGraph V}
variable {S X T R A B Q : Finset V} {x y u : V}

/-- The lower potential estimate inherited from a proper subset. -/
def TenOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ R ⊆ S, 5 ≤ R.card → 10 ≤ potential G R

omit [DecidableEq V] in
theorem TenOn.transfer [DecidableRel G.Adj] [DecidableRel F.Adj]
    (h : TenOn G S) (sub : R ⊆ S)
    (adj : ∀ a ∈ R, ∀ b ∈ R, F.Adj a b → G.Adj a b) : TenOn F R := by
  intro D ds size
  exact (h D (ds.trans sub) size).trans
    (potential_mono_edges D (fun a ha b hb => adj a (ds ha) b (ds hb)))

theorem OreJoin.restore (j : OreJoin G S F A K B x y) : OneMissing G F A x y := by
  refine ⟨j.hx,j.hy,j.ne,j.missing,?_⟩
  intro a ha b hb
  rw [j.edge_child _ ha _ hb, Sym2.eq_iff]

namespace FiveOreOn
variable [dec : DecidableRel G.Adj]

/-- Avoiding one vertex leaves a four-clique of low vertices whenever
the remaining large sets have potential at least ten. -/
theorem avoid_vertex (h : FiveOreOn G S) (hu : u ∈ S) (ok : TenOn G (S.erase u)) :
    ∃ Q ⊆ S.erase u, Q.card = 4 ∧ CliqueOn G Q ∧ ∀ v ∈ Q, degIn G S v = 4 := by
  classical
  revert dec u
  induction h with
  | @five G S size cl =>
    intro u dec hu _
    refine ⟨_,Subset.rfl,by rw [card_erase_of_mem hu,size],
      fun a ha b hb => cl a (mem_erase.mp ha).2 b (mem_erase.mp hb).2,?_⟩
    intro v hv
    have := cl.degIn_add_one (mem_erase.mp hv).2
    omega
  | @join G S F A K B x y j e s _ ih =>
    intro u dec hu ok
    have ua : u ∈ A := by
      by_contra no
      have sub : A ⊆ S.erase u := fun v hv => mem_erase.mpr
        ⟨fun eq => no (eq ▸ hv),j.support.symm ▸ mem_union_left _ hv⟩
      have := ok _ sub e.order.1
      rw [j.restore.potential_drop, e.potential_five] at this
      omega
    have bs : B ⊆ S.erase u := fun v hv => mem_erase.mpr
      ⟨fun eq => disjoint_left.mp j.disjoint ua (eq ▸ hv),j.support.symm ▸ mem_union_right _ hv⟩
    have good : TenOn K ((insert x B).erase x) := by
      rw [erase_insert j.x_out]
      exact ok.transfer bs (fun a ha b hb => (j.interior a ha b hb).mp)
    obtain ⟨Q,qs,four,cl,low⟩ := ih (mem_insert_self ..) good
    rw [erase_insert j.x_out] at qs
    refine ⟨Q,qs.trans bs,four,fun a ha b hb ne =>
      (j.interior a (qs ha) b (qs hb)).mp (cl a ha b hb ne),?_⟩
    intro v hv
    rw [j.deg_split_interior (qs hv), low v hv]

/-- In a nontrivial composition, avoiding a clique can cost one additional
low vertex, namely the other endpoint of the restored edge. -/
theorem avoid_clique (h : FiveOreOn G S) (xs : X ⊆ S) (cl : CliqueOn G X)
    (ok : TenOn G (S \ X)) (nontrivial : S.card ≠ 5) :
    ∃ Q ⊆ S \ X, Q.card = 4 ∧ CliqueOn G Q ∧
      (Q.filter fun v => 5 ≤ degIn G S v).card ≤ 1 := by
  classical
  cases h with
  | five n _ => exact (nontrivial n).elim
  | @join G S F A K B x y j e s =>
    by_cases xa : X ⊆ A
    · have bs : B ⊆ S \ X := by
        intro t ht
        exact mem_sdiff.mpr ⟨j.support.symm ▸ mem_union_right _ ht,
          fun h => disjoint_left.mp j.disjoint (xa h) ht⟩
      have good : TenOn K ((insert x B).erase x) := by
        rw [erase_insert j.x_out]
        exact ok.transfer bs (fun a ha b hb => (j.interior a ha b hb).mp)
      obtain ⟨Q,qs,four,c,low⟩ := s.avoid_vertex (mem_insert_self ..) good
      rw [erase_insert j.x_out] at qs
      refine ⟨Q,qs.trans bs,four,fun a ha b hb ne =>
        (j.interior a (qs ha) b (qs hb)).mp (c a ha b hb ne),?_⟩
      apply card_le_one.mpr
      intro a ha
      obtain ⟨aq,high⟩ := mem_filter.mp ha
      rw [j.deg_split_interior (qs aq),low a aq] at high
      omega
    have side := j.split_support xs cl xa
    obtain ⟨a,b,ab,bx⟩ : ∃ a b, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧ b ∉ X := by
      rcases j.avoid_both cl with no | no
      · exact ⟨y,x,.inr ⟨rfl,rfl⟩,no⟩
      · exact ⟨x,y,.inl ⟨rfl,rfl⟩,no⟩
    have aa : a ∈ A := by
      rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact j.hx
      · exact j.hy
    have sub : A.erase a ⊆ S \ X := by
      intro v hv
      obtain ⟨ne,va⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨j.support.symm ▸ mem_union_left _ va, ?_⟩
      intro vx
      have alt : v = x ∨ v = y :=
        (or_assoc.mpr (side v vx)).resolve_right (disjoint_left.mp j.disjoint va)
      have : v ≠ b := fun eq => bx (eq ▸ vx)
      grind
    have edges (u) (hu : u ∈ A.erase a) (v) (hv : v ∈ A.erase a) (edge : F.Adj u v) :
        G.Adj u v := by
      obtain ⟨ua,au⟩ := mem_erase.mp hu
      obtain ⟨va,av⟩ := mem_erase.mp hv
      have := (j.edge_child _ au _ av).mp edge
      grind
    obtain ⟨Q,qs,four,c,low⟩ := e.avoid_vertex aa (ok.transfer sub edges)
    refine ⟨Q,qs.trans sub,four,fun i hi k hk ne =>
      edges _ (qs hi) _ (qs hk) (c i hi k hk ne),?_⟩
    have only : (Q.filter fun v => 5 ≤ degIn G S v) ⊆ {b} := by
      intro v hv
      obtain ⟨vq,high⟩ := mem_filter.mp hv
      obtain ⟨ne,va⟩ := mem_erase.mp (qs vq)
      apply mem_singleton.mpr
      by_contra vb
      rw [j.deg_edge_interior va (by grind) (by grind),low v vq] at high
      omega
    simpa using card_le_card only

end FiveOreOn
end BK9.V3
