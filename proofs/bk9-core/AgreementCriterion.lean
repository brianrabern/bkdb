import AgreementGrid

/-! An equivalent local subgraph test, with no coloring quantifier. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y : V}

def Overlap (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ T x y, Common G S T x y ∧ ConnOn G T

theorem Least.noOverlap [Finite V] (h : Least G S) (p : Common G S T x y)
    (conn : ConnOn G T) : False := by
  apply h.noDiamond p
  by_cases both : HighAt G S x ∧ HighAt G S y
  · exact p.highClique h.crit h.frame both.1 both.2
  exact (p.shape h conn (fun a b => both ⟨a,b⟩)).2.1

/-- For the high pair even the two edges in the triple are automatic. -/
theorem Common.toTest (p : Common G S T x y) (crit : CriticalOn G S)
    (f : Frame G S) (hx : HighAt G S x) (hy : HighAt G S y) : Test G S := by
  classical
  have cl := p.highClique crit f hx hy
  have low : T ⊆ lowPart G 4 S :=
    fun i m => cold crit f hx hy p.ne p.miss (p.sub m) (p.l i m) (p.r i m)
  have d : LowTriangle G S T x y :=
    ⟨p.size,low,cl,p.sx,p.sy,p.ne,p.miss,p.l,p.r⟩
  have m := d.ordered crit
  obtain ⟨_,_,l,r,_⟩ := (m.ore_join crit).critical_degrees
    (m.edge_critical crit) (m.split_critical crit) (f.cap _ p.sx) (f.cap _ p.sy)
  exact localize m.subset hx hy l.le (r.le.trans (by decide))
    ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),p.ne,m.equal⟩

theorem overlapCriterion (V : Type*) [DecidableEq V] [Finite V] :
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      CriticalOn G S → Frame G S → FiveOreOn G S) ↔
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V),
      CriticalOn G S → Frame G S → S.card ≠ 5 → Overlap G S) := by
  classical
  constructor
  · intro all G _ S h f ne
    obtain ⟨T,x,y,d,_⟩ := ((all G S h f).has_terminal f.cap f.covered).resolve_left
      (fun k => ne k.1)
    exact ⟨T,x,y,⟨d.low.trans (filter_subset ..),d.size,d.hx,d.hy,d.ne,d.missing,
      d.first,d.second⟩,(clique_two_conn d.clique).1⟩
  intro find
  have all (n : ℕ) : Smaller V n := by
    induction n with
    | zero => intro _ _ _ m; omega
    | succ n ih =>
      intro G _ S m h f
      by_contra no
      have least : Least G S := ⟨h,f,fun H _ X l => ih H X (by omega),no⟩
      have ne : S.card ≠ 5 := by
        intro eq
        apply no
        apply FiveOreOn.five eq
        intro i im j jm ij
        by_contra miss
        have sub : anchors G S i ⊆ (S.erase i).erase j := by
          intro k a
          obtain ⟨km,e⟩ := mem_anchors.mp a
          exact mem_erase.mpr ⟨fun p => miss (p ▸ e),mem_erase.mpr ⟨e.ne.symm,km⟩⟩
        have b := (h.min_degree im).trans (card_le_card sub)
        rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,jm⟩),card_erase_of_mem im,eq] at b
        omega
      obtain ⟨_,_,_,p,conn⟩ := find G S h f ne
      exact least.noOverlap p conn
  exact fun G _ S => all (S.card+1) G S (by omega)

end BK9.V3.Agreement
