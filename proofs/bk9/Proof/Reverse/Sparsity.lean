import Reverse.Density

/-! Edge budgets for marked nodes. All counts are actual cardinalities,
with each internal edge of a vertex set counted in both directions by e2. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E M N Q : Finset V} {X Y : Finset (Finset V)} {x y : V}

def links (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  ∑ v ∈ S, degIn G T v

omit [DecidableEq V] in
theorem links_symm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    links G S T = links G T S := by
  simp only [links,degIn,anchors,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases a : G.Adj u v
  · simp [a,a.symm]
  · have b : ¬ G.Adj v u := fun h => a h.symm
    simp [a,b]

omit [DecidableEq V] in
theorem links_mono (G : SimpleGraph V) [DecidableRel G.Adj] (a : D ⊆ E) (b : M ⊆ N) :
    links G D M ≤ links G E N :=
  (sum_le_sum (fun v _ => degIn_mono (G := G) b v)).trans (sum_le_sum_of_subset a)

theorem links_union (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (h : Disjoint D E) : links G S (D ∪ E) = links G S D + links G S E := by
  simp only [links,degIn_union h,sum_add_distrib]

theorem edges_join (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint D E) :
    e2 G (D ∪ E) = e2 G D + e2 G E + 2 * links G D E := by
  change links G (D ∪ E) (D ∪ E) = links G D D + links G E E + _
  rw [links_union G _ h,links_symm G _ D,links_symm G _ E,
      links_union G _ h,links_union G _ h,links_symm G E D]
  omega

theorem clique_deg {n : ℕ} (h : G.IsNClique n Q) (hx : x ∈ Q) :
    degIn G Q x + 1 = n :=
  (CliqueOn.degIn_add_one (G := G) (D := Q)
    (fun _ a _ b ne => h.isClique a b ne) hx).trans h.card_eq

theorem five_edges (h : G.IsNClique 5 Q) : e2 G Q = 20 := by
  calc
    _ = ∑ _x ∈ Q, 4 := sum_congr rfl fun x hx => by have := clique_deg h hx; omega
    _ = _ := by simp [h.card_eq]

omit [DecidableRel G.Adj] in
@[simp] theorem mem_cut : x ∈ cut X ↔ ∃ Q ∈ X, x ∈ Q := by simp [cut]

omit [DecidableRel G.Adj] in
theorem Nodes.uniqueAt (n : Nodes G D X) (hx : x ∈ Q) (hq : Q ∈ X)
    (hr : E ∈ X) (he : x ∈ E) : Q = E :=
  (n Q hq).unique (n E hr) fun h => disjoint_left.mp h hx he

omit [DecidableRel G.Adj] in
theorem Nodes.restore (n : Nodes G D X) (s : Y ⊆ X) :
    keep D (X \ Y) = keep D X ∪ cut Y := by
  ext x
  simp only [keep,mem_sdiff,mem_union,mem_cut]
  constructor
  · rintro ⟨hD,h⟩
    by_cases hc : ∃ Q ∈ X, x ∈ Q
    · obtain ⟨Q,hq,hx⟩ := hc
      exact Or.inr ⟨Q,of_not_not fun hn => h ⟨Q,⟨hq,hn⟩,hx⟩,hx⟩
    · exact Or.inl ⟨hD,hc⟩
  · rintro (⟨a,b⟩ | ⟨Q,hq,hx⟩)
    · exact ⟨a,fun ⟨R,hr,h⟩ => b ⟨R,hr.1,h⟩⟩
    · refine ⟨(n _ (s hq)).1 hx,fun ⟨R,hr,h⟩ => hr.2 ?_⟩
      rwa [← n.uniqueAt hx (s hq) hr.1 h]

omit [DecidableRel G.Adj] in
theorem keep_disjoint (D : Finset V) (s : Y ⊆ X) : Disjoint (keep D X) (cut Y) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨Q,hq,h⟩ := mem_cut.mp hw
  exact (mem_sdiff.mp hv).2 (mem_cut.mpr ⟨Q,s hq,h⟩)

/-- Strict reinsertion inequality. The term e2 includes twenty per node. -/
theorem Marks.sparse (a : Marks G D X) (s : Y ⊆ X) (hy : Y.Nonempty) :
    e2 G (cut Y) + 2 * links G (cut Y) (keep D X) < 24 * Y.card := by
  have h := a.strict (sdiff_ssubset s hy)
  unfold score at h
  rw [a.nodes.restore s,edges_join G (keep_disjoint _ s),links_symm] at h
  have := card_sdiff_add_card_eq_card s
  omega

theorem Marks.one (a : Marks G D X) (hq : Q ∈ X) :
    links G Q (keep D X) ≤ 1 := by
  have h := a.sparse (singleton_subset_iff.mpr hq) (singleton_nonempty _)
  have e : cut {Q} = Q := by ext; simp
  rw [e,five_edges (a.nodes _ hq).2.1,card_singleton] at h
  omega

/-- External degree budget, counted with both ends of each link between
nodes. This form is convenient for removing a node and restoring it last. -/
theorem Marks.budget (a : Marks G D X) (s : Y ⊆ X) (hy : Y.Nonempty) :
    (∑ Q ∈ Y, links G Q ((cut Y ∪ keep D X) \ Q)) + links G (cut Y) (keep D X)
      < 4 * Y.card := by
  let U := cut Y ∪ keep D X
  have ny := a.nodes.mono s
  have each : ∀ Q ∈ Y, links G Q U = 20 + links G Q (U \ Q) := by
    intro Q hQ
    have sub : Q ⊆ U := fun v hv => mem_union_left _ (mem_cut.mpr ⟨Q,hQ,hv⟩)
    have dj : Disjoint Q (U \ Q) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have e := links_union G Q dj
    rw [union_sdiff_of_subset sub] at e
    exact e.trans (congrArg (· + _) (five_edges (ny _ hQ).2.1))
  have total : links G (cut Y) U = ∑ Q ∈ Y, links G Q U :=
    sum_biUnion ny.disj
  rw [sum_congr rfl each, sum_add_distrib, sum_const, smul_eq_mul] at total
  unfold U at *
  rw [links_union G _ (keep_disjoint _ s).symm] at total
  have h := a.sparse s hy
  change links G (cut Y) (cut Y) + _ < _ at h
  omega

theorem Marks.peel (a : Marks G D X) (s : Y ⊆ X) (hy : Y.Nonempty) :
    ∃ Q ∈ Y, links G Q ((cut Y ∪ keep D X) \ Q) ≤ 3 := by
  by_contra! hn
  have h := sum_le_sum (s := Y) (fun Q hQ => Nat.succ_le_of_lt (hn Q hQ))
  rw [sum_const,smul_eq_mul] at h
  have := a.budget s hy
  omega
end BK9.Reverse
