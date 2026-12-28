import AgreementOre

/-! A three-deletion reformulation. The test has no Ore, critical subgraph,
or connectivity predicate. Criticality enters in the equivalence. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R : Finset V} {x y : V}

/-- Delete two neighbors of one high and one of another. The third deletion
may coincide with one of the first two. -/
def Test (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∃ x y a b c, HighAt G S x ∧ HighAt G S y ∧
    a ∈ anchors G S x ∧ b ∈ anchors G S x ∧ a ≠ b ∧ c ∈ anchors G S y ∧
    ForcedPair G (S \ {a,b,c}) x y

theorem localize (sub : R ⊆ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 4) (a : ForcedPair G R x y) : Test G S := by
  have diff (i) : degIn G R i + #(anchors G (S \ R) i) = degIn G S i := by
    rw [← union_sdiff_of_subset sub,degIn_union disjoint_sdiff]
    simp [union_sdiff_of_subset sub,degIn]
  have l := diff x
  have r := diff y
  rw [hx.2] at l
  rw [hy.2] at r
  obtain ⟨A,asub,sz⟩ := exists_subset_card_eq (s := anchors G (S \ R) x)
    (n := 2) (by omega)
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
  obtain ⟨k,km⟩ := card_pos.mp (show 0 < #(anchors G (S \ R) y) by omega)
  obtain ⟨im,ie⟩ := mem_anchors.mp (asub (mem_insert_self ..))
  obtain ⟨jm,je⟩ := mem_anchors.mp (asub (mem_insert_of_mem (mem_singleton_self ..)))
  obtain ⟨km,ke⟩ := mem_anchors.mp km
  have up : R ⊆ S \ {i,j,k} := by
    intro w m
    refine mem_sdiff.mpr ⟨sub m,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact (mem_sdiff.mp im).2 m
    · exact (mem_sdiff.mp jm).2 m
    · exact (mem_sdiff.mp km).2 m
  exact ⟨x,y,i,j,k,hx,hy,mem_anchors.mpr ⟨(mem_sdiff.mp im).1,ie⟩,
    mem_anchors.mpr ⟨(mem_sdiff.mp jm).1,je⟩,ne,mem_anchors.mpr ⟨(mem_sdiff.mp km).1,ke⟩,
    up a.1,up a.2.1,a.2.2.1,fun c h => a.2.2.2 c (h.restrict up (fun _ _ _ _ e => e))⟩

theorem ofSeparator (crit : CriticalOn G S) (f : Frame G S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (sep : ¬ ConnOn G ((S.erase x).erase y)) :
    Test G S := by
  classical
  obtain ⟨L,R,p⟩ := crit.ordered_shores hx hy ne sep
  obtain ⟨a,b,c,d,_⟩ := (p.ore_join crit).critical_degrees
    (p.edge_critical crit) (p.split_critical crit) (f.cap _ hx) (f.cap _ hy)
  exact localize p.subset ⟨hx,a⟩ ⟨hy,b⟩ c.le (d.le.trans (by decide))
    ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),ne,p.equal⟩

theorem ofOre (crit : CriticalOn G S) (f : Frame G S) (ore : FiveOreOn G S)
    (non : S.card ≠ 5) : Test G S := by
  classical
  obtain ⟨T,x,y,d,a,b⟩ := (ore.has_terminal f.cap f.covered).resolve_left (fun k => non k.1)
  have p := d.ordered crit
  obtain ⟨_,_,l,r,_⟩ := (p.ore_join crit).critical_degrees
    (p.edge_critical crit) (p.split_critical crit) (f.cap _ d.hx) (f.cap _ d.hy)
  exact localize p.subset ⟨d.hx,a⟩ ⟨d.hy,b⟩ l.le (r.le.trans (by decide))
    ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),d.ne,p.equal⟩

theorem ofTest [Finite V] (crit : CriticalOn G S) (f : Frame G S)
    (ih : Smaller V S.card) (test : Test G S) : FiveOreOn G S := by
  obtain ⟨x,y,i,j,k,hx,hy,im,jm,ne,km,a⟩ := test
  have sub : S \ {i,j,k} ⊂ S := ⟨sdiff_subset,fun h =>
    (mem_sdiff.mp (h (mem_anchors.mp im).1)).2 (mem_insert_self ..)⟩
  apply forced_ore crit f ih sub hx hy _ _ a
  · have l := reserve sub.1 (insert_subset im (singleton_subset_iff.mpr jm))
      (by simp [Finset.disjoint_left]; tauto)
    rw [card_pair ne,hx.2] at l
    omega
  have r := reserve sub.1 (singleton_subset_iff.mpr km) (by simp)
  rw [card_singleton,hy.2] at r
  omega

/-- The universal assertion, for any fixed finite ambient type. -/
theorem criterion (V : Type*) [DecidableEq V] [Finite V] :
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      CriticalOn G S → Frame G S → FiveOreOn G S) ↔
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      CriticalOn G S → Frame G S → S.card ≠ 5 → Test G S) := by
  refine ⟨fun Gs G _ S h f => ofOre h f (Gs G S h f),?_⟩
  intro t
  have all (n : ℕ) : Smaller V n := by
    induction n with
    | zero => intro _ _ _ m; omega
    | succ n ih =>
      intro G _ S m h f
      by_cases eq : S.card = 5
      · have cl : CliqueOn G S := by
          intro i im j jm ne
          by_contra no
          have sub : anchors G S i ⊆ (S.erase i).erase j := by
            intro k l
            obtain ⟨km,e⟩ := mem_anchors.mp l
            exact mem_erase.mpr ⟨fun a => no (a ▸ e),mem_erase.mpr ⟨e.ne.symm,km⟩⟩
          have b := (h.min_degree im).trans (card_le_card sub)
          rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,jm⟩),card_erase_of_mem im,eq] at b
          omega
        exact .five eq cl
      exact ofTest h f (fun H _ X l => ih H X (by omega)) (t G S h f eq)
  exact fun G _ S => all (S.card+1) G S (by omega)
end BK9.V3.Agreement
