import Partition.Records

/-! # A353 v2 IV §3. Automatic registration at both kinds of activation -/

namespace BK9.V3.Partition

open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H Q : Finset V} {x : V} {F : Book V}

def occupied (F : Book V) : Finset V := univ.filter fun i => F i ≠ none

omit [DecidableRel G.Adj] in
theorem Well.vacant (well : Well G B F) (free : x ∉ B) : ∃ i, F i = none := by
  by_contra! full
  have pick (i : V) : ∃ u ∈ B, ∃ Q w, F i = some (Q,w) ∧ u ∈ Q := by
    obtain ⟨⟨Q,w⟩, data⟩ := Option.ne_none_iff_exists'.mp (full i)
    have label := well.label _ _ _ data
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by rw [label.four.card_eq]; decide)
    exact ⟨v,label.sub hv,Q,w,data,hv⟩
  choose row mem sets records data inside using pick
  have le : (univ : Finset V).card ≤ B.card := by
    apply card_le_card_of_injOn row (fun i _ => mem i)
    intro i _ j _ eq
    by_contra ne
    exact disjoint_left.mp (well.apart _ _ _ _ _ _ (data i) (data j) ne)
      (inside i) (eq.symm ▸ inside j)
  exact free ((eq_of_subset_of_card_le (subset_univ B) le).symm ▸ mem_univ x)

/-- Requests made before filling a nonlarge hole. -/
def Request (G : SimpleGraph V) [DecidableRel G.Adj] (B H Q : Finset V) (x : V) : Prop :=
  Hole B H x ∧ ¬ Large G x ∧ Q ⊆ B ∧ Unique G (insert x B) (insert x Q) ∧
    (cost G (insert x B) ≤ cost G B + 4 ∨ (releases G (insert x B) (insert x Q)).card = 2)

omit [Fintype V] in
theorem Request.record (r : Request G B H Q x) : Recorded G B Q x := by
  obtain ⟨hx, small, sub, u, _⟩ := r
  have fresh : x ∉ Q := fun hm => hx.1 (sub hm)
  have four := u.five.erase_of_mem (mem_insert_self _ _)
  rw [erase_insert fresh] at four
  exact ⟨sub, four, fun v hv => u.five.isClique (mem_insert_self _ _)
    (mem_insert_of_mem hv) (fun eq => fresh (eq.symm ▸ hv)), small⟩

theorem Request.apart (r : Request G B H Q x) (h : Primary G B H) (m : Reverse.Minimum G)
    (well : Well G B F) (miss : ¬ ∃ i w, F i = some (Q,w))
    (i : V) (A : Finset V) (w : V) (hi : F i = some (A,w)) : Disjoint Q A := by
  have old := well.label _ _ _ hi
  have fresh := r.record.record.outside
  have reg := r.2.2.2.2.imp_right Eq.le
  by_contra hit
  have eq := h.nonoverlap r.1 m.degree_le r.2.2.2.1 reg old.sub old.four
    (by rw [erase_insert fresh]; exact fun d => hit d.symm)
  rw [erase_insert fresh] at eq
  exact miss ⟨i,w,eq ▸ hi⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Well.add (well : Well G B F) (i : V)
    (r : Recorded G B Q x)
    (sep : ∀ j A w, F j = some (A,w) → Disjoint Q A) :
    Well G B (Function.update F i (some (Q,x))) := by
  constructor
  · intro j A w hj
    by_cases eq : j = i
    · subst j
      rw [Function.update_self] at hj
      cases hj
      exact r
    rw [Function.update_of_ne eq] at hj
    exact well.label j A w hj
  intro j k A C a c hj hk ne
  by_cases ji : j = i
  · subst j
    rw [Function.update_self] at hj
    rw [Function.update_of_ne ne.symm] at hk
    cases hj
    exact sep k C c hk
  rw [Function.update_of_ne ji] at hj
  by_cases ki : k = i
  · subst k
    rw [Function.update_self] at hk
    cases hk
    exact (sep j A a hj).symm
  rw [Function.update_of_ne ki] at hk
  exact well.apart j k A C a c hj hk ne

/-- Complete the registrations without changing any previously filled index. -/
structure Extends (G : SimpleGraph V) [DecidableRel G.Adj] (B H : Finset V) (F K : Book V) :
    Prop where
  well : Well G B K
  keep : ∀ i A a, F i = some (A,a) → K i = some (A,a)
  fresh : ∀ i A a, K i = some (A,a) → F i = some (A,a) ∨ Request G B H A a

def Complete (G : SimpleGraph V) [DecidableRel G.Adj] (B H : Finset V) (K : Book V) : Prop :=
  ∀ Q x, Request G B H Q x → ∃ i w, K i = some (Q,w)

theorem Primary.register (h : Primary G B H) (m : Reverse.Minimum G) (well : Well G B F) :
    ∃ K, Extends G B H F K ∧ Complete G B H K := by
  classical
  let books := (univ : Finset (Book V)).filter fun K => Extends G B H F K
  have nonempty : books.Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_univ _, well, fun _ _ _ h => h, fun _ _ _ h => Or.inl h⟩⟩
  obtain ⟨K,hk,maximal⟩ := exists_max_image books (fun L => (occupied L).card) nonempty
  have ext := (mem_filter.mp hk).2
  refine ⟨K,ext,?_⟩
  intro Q x r
  by_contra miss
  obtain ⟨i,free⟩ := ext.well.vacant r.1.1
  let L := Function.update K i (some (Q,x))
  have next : Extends G B H F L := by
    refine ⟨ext.well.add i r.record (r.apart h m ext.well miss), ?_, ?_⟩
    · intro j A a hj
      have keep := ext.keep j A a hj
      have ne : j ≠ i := by rintro rfl; rw [free] at keep; contradiction
      exact (Function.update_of_ne ne _ _).trans keep
    intro j A a hj
    by_cases eq : j = i
    · subst j
      rw [show L i = some (Q,x) from Function.update_self ..] at hj
      cases hj
      exact Or.inr r
    apply ext.fresh j A a
    rwa [show L j = K j from Function.update_of_ne eq _ _] at hj
  have more : occupied K ⊂ occupied L := by
    have sub : occupied K ⊆ occupied L := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact (mem_filter.mp hj).2 free
      simpa [occupied, L, ne] using hj
    exact (ssubset_iff_of_subset sub).mpr ⟨i, by simp [occupied,L], by simp [occupied,free]⟩
  exact (not_le_of_gt (card_lt_card more)) (maximal L (mem_filter.mpr ⟨mem_univ _,next⟩))

end BK9.V3.Partition
