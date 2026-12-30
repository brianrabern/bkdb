import BoundaryPeel

/-! # Circuits of responsive contacts

Remove D first. A path back to D can be read backwards, deleting a
piece with the vertex that can repair it. Only the last port y may
disappear from the boundary of D. The first port x is now free. -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


inductive Strip (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) :
    Finset V → Prop
  | start : Strip G S D (S \ D)
  | drop {R : Finset V} {v : V} : Strip G S D R → v ∈ R → degIn G R v ≤ 3 →
      Strip G S D (R.erase v)
  | step {R P : Finset V} {v : V} : Strip G S D R → P ⊆ R → P ⊆ lo G S →
      P.Nonempty → FreeAt G (R \ P) v → Responsive G P v →
      Strip G S D ((R \ P).erase v)

theorem Strip.restores (s : Strip G S D R) : Restores G (S \ D) R := by
  induction s with
  | start => exact ⟨Subset.rfl,fun c p => ⟨c,p,fun _ _ => rfl⟩⟩
  | @drop U v _ i k r =>
    apply r.trans
    rw [← sdiff_singleton_eq_erase]
    refine ⟨sdiff_subset,fun c p => ?_⟩
    have cn : ConnOn G {v} := by
      intro u a v b
      rw [mem_singleton.mp a,mem_singleton.mp b]
    obtain ⟨d,t,m⟩ := extend_patch (singleton_subset_iff.mpr i) cn
      (fun _ a => by rw [mem_singleton.mp a]; exact k.trans (by decide)) (mem_singleton_self _) k p
    exact ⟨d,t,fun _ a => m _ (mem_sdiff.mp a).2⟩
  | step _ i l n h b r => exact r.trans (peel_step (r.sub.trans sdiff_subset) l i n h b)

/-- The stripped graph still contains x and every other port except
possibly y. All low neighbours of x have disappeared. -/
def ReturnVia (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (x y : V) :=
  ∃ R, Strip G S D R ∧ x ∈ R ∧ (∀ v ∈ R, G.Adj x v → v ∈ hi G S) ∧
    ∀ v ∈ S \ D, v ≠ y → (∃ i ∈ D, G.Adj i v) → v ∈ R

structure Base (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) : Prop where
  crit : CriticalOn G S
  low : D ⊆ lo G S
  ne : D.Nonempty
  two : ∀ v ∈ hi G S, degIn G (hi G S) v ≤ 2

namespace Base
variable (b : Base G S D)
include b

theorem start : ∃ c, FourOn G (S \ D) c := by
  obtain ⟨v,i⟩ := b.ne
  obtain ⟨c,p,t⟩ := b.crit.colour_proper (show S \ D ⊂ S from
    ⟨sdiff_subset,fun k => (mem_sdiff.mp (k (low_sub (b.low i)))).2 i⟩)
  exact ⟨c,p,t⟩

theorem outside (i : x ∈ hi G S) : x ∈ S \ D :=
  mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,fun h => (mem_sdiff.mp i).2 (b.low h)⟩

theorem choice (p : FourOn G (S \ D) c) (i : x ∈ hi G S) :
    ∃ a, c x ≠ a ∧ FourOn G (hi G S) (update c x a) :=
  spare ⟨fun _ j => p.bound _ (b.outside j),
    fun _ j _ k => p.valid _ (b.outside j) _ (b.outside k)⟩ x (b.two _ i)

theorem exchange (p : FourOn G (S \ D) c) (i : x ∈ hi G S) (j : y ∈ hi G S)
    (ne : x ≠ y) (r : ReturnVia G S D x y) (t : Balanced G w D)
    (nx : weight G D w x ≠ 0) (n : c x ≠ a) (q : FourOn G (hi G S) (update c x a)) :
    (c x = c y ∧ weight G D w x = -weight G D w y) ∨
    (a = c y ∧ weight G D w x = weight G D w y) := by
  obtain ⟨U,s,h,adj,keep⟩ := r
  have l := s.restores
  have ha := q.bound _ i
  rw [update_self] at ha
  have u : FourOn G U c := ⟨fun _ o => p.bound _ (l.sub o),
    fun _ e _ f => p.valid _ (l.sub e) _ (l.sub f)⟩
  have free (v) (m : v ∈ U) (e : G.Adj x v) : c v ≠ a := by
    have z := q.valid x i v (adj v m e) e
    rw [update_self,update_of_ne e.ne.symm] at z
    exact z.symm
  obtain ⟨d,g,f⟩ := l.back _ (repaint u ha free)
  apply two_changes (F := d y) nx (p.bound _ (b.outside i)) ha n
  intro z hz
  have law := exterior b.crit b.low b.ne t
  have eq := law.local_sum p g
    (insert_subset (b.outside i) (singleton_subset_iff.mpr (b.outside j)))
    (fun v e o m => by
      simp only [mem_insert,mem_singleton,not_or] at o
      have hit : ∃ k ∈ D, G.Adj k v := by
        by_contra! miss
        exact m (sum_eq_zero fun _ a => ite_eq_right (miss _ a))
      rw [f v (keep v e o.2 hit),update_of_ne o.1]) hz
  simpa only [sum_insert (show x ∉ ({y} : Finset V) by simp [ne]),sum_singleton,
    f x h,update_self] using eq

theorem transfer (i : x ∈ hi G S) (j : y ∈ hi G S)
    (r : ReturnVia G S D x y) (m : Responsive G D x) :
    Responsive G D y ∧ ¬G.Adj x y := by
  by_cases e : x = y
  · subst y; exact ⟨m,by simp⟩
  obtain ⟨c,p⟩ := b.start
  obtain ⟨a,n,q⟩ := b.choice p i
  obtain ⟨w,t,nx⟩ := m
  have z := b.exchange p i j e r t nx n q
  refine ⟨⟨w,t,by rcases z with z|z <;> omega⟩,fun edge => ?_⟩
  have v := (z.resolve_left fun l => p.valid _ (b.outside i) _ (b.outside j) edge l.1).1
  have l := q.valid _ i _ j edge
  rw [update_self,update_of_ne edge.ne.symm] at l
  exact l v

/-- There cannot even be a transitive triple of returns. The three
deletion sequences can be chosen completely independently. -/
theorem no_fork (i : x ∈ hi G S) (j : y ∈ hi G S) (l : z ∈ hi G S)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (r : ReturnVia G S D x y) (s : ReturnVia G S D x z)
    (u : ReturnVia G S D y z) (m : Responsive G D x) : False := by
  obtain ⟨c,p⟩ := b.start
  obtain ⟨a,n,q⟩ := b.choice p i
  obtain ⟨d,h,f⟩ := b.choice p j
  obtain ⟨w,t,nx⟩ := m
  have A := b.exchange p i j xy r t nx n q
  have B := b.exchange p i l xz s t nx n q
  have ny : weight G D w y ≠ 0 := by rcases A with A|A <;> omega
  exact incompatible nx n h A B (b.exchange p j l yz u t ny h f)

end Base

#print axioms Base.transfer
#print axioms Base.no_fork
end ThreeEdges.Boundary
