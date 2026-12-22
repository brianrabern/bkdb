import Partition.Overlap

/-! # A353 v2 IV §2. At two equality rows every remaining exit is a bridge -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B H L Q A R : Finset V} {x y : V} {e f : V × V}

/-- The edge e is the only edge crossing a cut of the given side. -/
def OnlyExit (G : SimpleGraph V) (L : Finset V) (e : V × V) : Prop :=
  ∃ T ⊆ L, e.1 ∉ T ∧ e.2 ∈ T ∧
    ∀ u ∈ L, u ∉ T → ∀ v ∈ T, G.Adj u v → (u,v) = e

theorem exit_of_closed (d : Disjoint R A) (he : e ∈ links G A R)
    (sub : B ⊆ A) (closed : Closed G A B) (hit : e.2 ∈ B)
    (only : ∀ f ∈ links G A R, f.2 ∈ B → f = e) : OnlyExit G (R ∪ A) e := by
  refine ⟨B, sub.trans subset_union_right, ?_, hit, ?_⟩
  · exact fun h => disjoint_left.mp d (mem_links.mp he).1.1 (sub h)
  intro u hu miss v hv adj
  rcases mem_union.mp hu with ur | ua
  · exact only (u,v) (mem_links.mpr ⟨⟨ur, sub hv⟩, adj⟩) hv
  exact (miss (closed _ hv _ ua adj.symm)).elim

/-- The one possible nonsingle exit is still a bridge. Its outer shore
omits all counted components not containing its exterior endpoint. -/
theorem exit_of_others (d : Disjoint R A) (he : e ∈ links G A R)
    (rest : ∀ f ∈ links G A R, f ≠ e → Single G A (links G A R) f) :
    OnlyExit G (R ∪ A) e := by
  classical
  let T := A.filter fun v => ∀ C ∈ counted G A, v ∈ C → e.2 ∈ C
  have closed : Closed G A T := by
    intro v hv u hu adj
    exact mem_filter.mpr ⟨hu, fun C c uc => (mem_filter.mp hv).2 C c
      ((mem_counted.mp c).2.2 _ uc _ (mem_filter.mp hv).1 adj.symm)⟩
  apply exit_of_closed d he (filter_subset _ _) closed
    (mem_filter.mpr ⟨(mem_links.mp he).1.2, fun _ _ h => h⟩)
  intro f hf hit
  by_contra ne
  obtain ⟨C, c, fc, only⟩ := rest f hf ne
  exact ne (only e he ((mem_filter.mp hit).2 C c fc)).symm

theorem single_exit (d : Disjoint R A) (he : e ∈ links G A R)
    (plain : Single G A (links G A R) e) : OnlyExit G (R ∪ A) e := by
  obtain ⟨C, c, mem, only⟩ := plain
  obtain ⟨sub, _, closed⟩ := mem_counted.mp c
  exact exit_of_closed d he sub closed mem only

theorem only_extra (sub : Q ⊆ L) (five : G.IsNClique 5 Q) (degree : degIn G L y = 5)
    (hy : y ∈ Q) : degIn G (L \ Q) y = 1 := by
  have four : degIn G Q y = 4 := by
    have eq : anchors G (Q.erase y) y = anchors G Q y := by
      ext u
      simp only [mem_anchors, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
    have h := clique_deg five hy
    unfold degIn at h ⊢
    rwa [eq] at h
  have d : Disjoint Q (L \ Q) := disjoint_left.mpr fun _ h hm => (mem_sdiff.mp hm).2 h
  have eq := degIn_union (G := G) d y
  rw [union_sdiff_of_subset sub] at eq
  omega

variable [Fintype V]

theorem Primary.two_bridges (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9) (u : Unique G (insert x B) Q)
    (big : cost G (insert x B) = cost G B + 5)
    (two : (releases G (insert x B) Q).card ≤ 2)
    (he : e ∈ links G (insert x B \ Q) (Q.erase x)) : OnlyExit G B e := by
  let A := insert x B \ Q
  let R := Q.erase x
  let E := links G A R
  have xq := five_mem h.left u.sub u.five
  have d : Disjoint R A :=
    disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp hn).2 (mem_erase.mp hm).2
  have eq : R ∪ A = B := by
    have side : R ∪ A = (insert x B).erase x := by
      unfold R A
      ext v
      simp only [mem_union, mem_erase, mem_sdiff]
      have hv : v ∈ Q → v ∈ insert x B := fun hm => u.sub hm
      have ne : v ∉ Q → v ≠ x := fun h eq => h (eq.symm ▸ xq)
      tauto
    rwa [erase_insert hx.1] at side
  rw [← eq]
  by_cases single : Single G A E e
  · exact single_exit d he single
  have xr : x ∈ releases G (insert x B) Q :=
    mem_filter.mpr ⟨xq, by rwa [erase_insert hx.1]⟩
  have one : ((releases G (insert x B) Q).erase x).card ≤ 1 := by
    rw [card_erase_of_mem xr]
    omega
  have exc {f : V × V} (hf : f ∈ E) (no : ¬ Single G A E f) :
      f.1 ∈ (releases G (insert x B) Q).erase x ∧ degIn G A f.1 = 1 := by
    have mem := mem_erase.mp (mem_links.mp hf).1.1
    have lower := exceptional_mono (erase_subset x Q)
      (exceptional_iff.mpr (show ∃ y, (f.1,y) ∈ E ∧ ¬ Single G A E (f.1,y) from
        ⟨f.2,hf,no⟩))
    have choice := (h.nonordinary_iff hx u big mem.2).mpr lower
    have deg := (h.nonordinary_exchange hx bound u big mem.2 lower).2.1
    exact ⟨mem_erase.mpr ⟨mem.1, mem_filter.mpr ⟨mem.2, choice⟩⟩,
      only_extra u.sub u.five deg mem.2⟩
  apply exit_of_others d he
  intro f hf ne
  by_contra no
  obtain ⟨er, deg⟩ := exc he single
  have same := card_le_one.mp one _ er _ (exc hf no).1
  have fit : (anchors G A e.1).card ≤ 1 := deg.le
  have ye := mem_anchors.mpr (show e.2 ∈ A ∧ G.Adj e.1 e.2 from
    ⟨(mem_links.mp he).1.2, (mem_links.mp he).2⟩)
  have yf : f.2 ∈ anchors G A e.1 := by
    rw [same]
    exact mem_anchors.mpr ⟨(mem_links.mp hf).1.2, (mem_links.mp hf).2⟩
  exact ne (Prod.ext same.symm (card_le_one.mp fit _ yf _ ye))

end BK9.V3.Partition
