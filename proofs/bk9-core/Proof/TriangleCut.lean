import PairDegrees

/-! # A low triangle with two common neighbours -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V} {x y : V}

omit [DecidableEq V] in
theorem five_bad (size : T.card = 5) (cl : CliqueOn G T) : ¬ ColOn G T 4 := by
  rintro ⟨c, b, valid⟩
  have inj : Set.InjOn c ↑T := fun u hu v hv eq =>
    by_contra fun ne => valid _ hu _ hv (cl _ hu _ hv ne) eq
  have sub : T.image c ⊆ range 4 := image_subset_iff.mpr fun u hu => mem_range.mpr (b u hu)
  have := card_le_card sub
  rw [card_image_of_injOn inj, size, card_range] at this
  omega

theorem CriticalOn.five_eq (h : CriticalOn G S) (sub : T ⊆ S)
    (size : T.card = 5) (cl : CliqueOn G T) : T = S := by
  by_contra ne
  exact five_bad size cl (h.colour_proper (ssubset_of_subset_of_ne sub ne))

theorem CriticalOn.no_high_five [DecidableRel G.Adj] (h : CriticalOn G S) (sub : T ⊆ S)
    (size : T.card = 5) (cl : CliqueOn G T) (hx : x ∈ T) (high : 5 ≤ degIn G S x) : False := by
  rw [← h.five_eq sub size cl] at high
  have := cl.degIn_add_one hx
  omega

theorem extend_clique (cl : CliqueOn G T) (adj : ∀ v ∈ T, G.Adj x v) :
    CliqueOn G (insert x T) := by
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl | lu <;> rcases mem_insert.mp hv with rfl | lv
  · exact (ne rfl).elim
  · exact adj _ lv
  · exact (adj _ lu).symm
  · exact cl _ lu _ lv ne

variable [DecidableRel G.Adj]

/-- A triangle of lows together with its two distinct, nonadjacent tips. -/
structure LowTriangle (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (x y : V) :
    Prop where
  size : T.card = 3
  low : T ⊆ lowPart G 4 S
  clique : CliqueOn G T
  hx : x ∈ S
  hy : y ∈ S
  ne : x ≠ y
  missing : ¬ G.Adj x y
  first : ∀ u ∈ T, G.Adj x u
  second : ∀ u ∈ T, G.Adj y u

namespace LowTriangle
variable (d : LowTriangle G S T x y)
include d

omit [DecidableEq V] in
theorem x_out : x ∉ T := fun hx => (d.first x hx).ne rfl
omit [DecidableEq V] in
theorem y_out : y ∉ T := fun hy => (d.second y hy).ne rfl
theorem x_not : x ∉ insert y T := by simp [d.ne,d.x_out]
theorem sub : insert x (insert y T) ⊆ S :=
  insert_subset d.hx (insert_subset d.hy (d.low.trans (filter_subset ..)))

theorem card_five : (insert x (insert y T)).card = 5 := by
  rw [card_insert_of_notMem d.x_not, card_insert_of_notMem d.y_out,d.size]

theorem restored : CliqueOn (G ⊔ edge x y) (insert x (insert y T)) := by
  have inner := extend_clique d.clique d.second
  apply extend_clique
  · exact fun u hu v hv ne => (sup_adj ..).mpr (.inl (inner u hu v hv ne))
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩, d.ne⟩))
    · exact (sup_adj ..).mpr (.inl (d.first _ hv))

theorem equal {c : V → ℕ} (hc : FourOn G (insert x (insert y T)) c) : c x = c y := by
  by_contra ne
  apply five_bad d.card_five d.restored
  refine ⟨c, hc.bound, ?_⟩
  intro u hu v hv e
  rcases (sup_adj ..).mp e with e | f
  · exact hc.valid _ hu _ hv e
  · rcases ((edge_adj ..).mp f).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne
    · exact fun eq => ne eq.symm

theorem neighbors {u : V} (hu : u ∈ T) :
    anchors G S u = (insert x (insert y T)).erase u := by
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨ne, hv⟩ := mem_erase.mp hv
    refine mem_anchors.mpr ⟨d.sub hv, ?_⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact (d.first _ hu).symm
    rcases mem_insert.mp hv with rfl | hv
    · exact (d.second _ hu).symm
    exact d.clique _ hu _ hv ne.symm
  · have hu' : u ∈ insert x (insert y T) := mem_insert_of_mem (mem_insert_of_mem hu)
    change degIn G S u ≤ _
    rw [(mem_filter.mp (d.low hu)).2, card_erase_of_mem hu', d.card_five]

theorem ordered (h : CriticalOn G S) :
    OrderedShores G S T (S \ insert x (insert y T)) x y := by
  let R := S \ insert x (insert y T)
  have dis : Disjoint (insert x (insert y T)) R := disjoint_sdiff
  have outX : x ∉ R := disjoint_left.mp dis (mem_insert_self ..)
  have outY : y ∉ R := disjoint_left.mp dis (mem_insert_of_mem (mem_insert_self ..))
  have cov : S = insert x (insert y (T ∪ R)) := by
    rw [← insert_union, ← insert_union]
    exact (union_sdiff_of_subset d.sub).symm
  have nonempty : R.Nonempty := by
    by_contra none
    rw [not_nonempty_iff_eq_empty.mp none, union_empty] at cov
    have sub : anchors G S x ⊆ T := by
      intro v hv
      obtain ⟨hv, e⟩ := mem_anchors.mp hv
      rw [cov, mem_insert, mem_insert] at hv
      exact (hv.resolve_left e.ne.symm).resolve_left fun eq => d.missing (eq ▸ e)
    have := (h.min_degree d.hx).trans (card_le_card sub)
    rw [d.size] at this
    omega
  have p : PairShores G S T R x y := by
    refine ⟨cov, by simp [d.x_out,outX], by simp [d.y_out,outY], d.ne,
      dis.mono_left (fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv)),
      card_pos.mp (by rw [d.size]; decide), nonempty, ?_⟩
    intro u hu v hv e
    have mem : v ∈ anchors G S u := mem_anchors.mpr ⟨(mem_sdiff.mp hv).1, e⟩
    rw [d.neighbors hu] at mem
    exact disjoint_left.mp dis (mem_erase.mp mem).2 hv
  rcases p.order h with a | a
  · exact a
  · obtain ⟨c, hc⟩ := p.colour h
    exact (a.different _ hc (d.equal hc)).elim

end LowTriangle
end BK9.V3
