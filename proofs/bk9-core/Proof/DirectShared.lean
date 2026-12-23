import DirectSteps

/-! # XIV §4.1, extending two pairs of twins on the same six. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R : Finset V} {q y p z a b s u v : V} {f : Frame G A q y} {g : Frame G B p z}

structure Shared (f : Frame G A q y) (g : Frame G B p z) (a b : V) : Prop where
  l : f.Twin
  r : g.Twin
  la : a ∈ f.E q
  rb : b ∈ g.E p
  ao : a ∈ outer f g
  bo : b ∈ outer f g
  across : ∀ x ∈ g.T, ∀ y ∈ f.T, G.Adj x y
  clean : Disjoint A g.block
  other : Disjoint B f.block
  sy : y ∉ g.block
  sz : z ∉ f.block
  take : g.B ⊆ f.block
  sa : ∀ x ∈ A, ¬ G.Adj x a
  pick : ∃ v ∈ f.B, v ∉ g.T ∧ ¬ G.Adj v a
  ab : G.Adj a b
  az : G.Adj a z
  by' : G.Adj b y

theorem Shared.endgame (k : Shared f g a b) (m : Minimum G)
    (hs : s ∈ A) (hu : u ∈ A) (hv : v ∈ f.B) (vo : v ∉ g.T)
    {c : V → ℕ} (gc : Saved G (outer f g \ {a,b}) c s v a u) : False := by
  obtain ⟨X,xu,hc,arm⟩ := gc.arm m hs hv k.la (mem_union_left _ hu)
  let R := (outer f g \ {a,b}) ∪ {s,v,a} ∪ X
  have sub : R ⊆ (outer f g).erase b ∪ insert v A := by
    have ot : outer f g \ {a,b} ⊆ (outer f g).erase b := fun x h =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp h).2 (by simp [e]),(mem_sdiff.mp h).1⟩
    exact union_subset (union_subset (ot.trans subset_union_left)
      (insert_subset (by simp [hs]) (insert_subset (by simp) (singleton_subset_iff.mpr
        (mem_union_left _ (mem_erase.mpr ⟨k.ab.ne,k.ao⟩))))))
      (xu.trans (singleton_subset_iff.mpr (by simp [hu])))
  have no (x) (i : x ∈ f.block ∨ x ∈ g.block) (j : x ≠ v) (l : x ∉ A) : x ∉ R := by
    intro h
    rcases mem_union.mp (sub h) with r|r
    · have t := mem_inter.mp (mem_erase.mp r).2
      exact i.elim (mem_sdiff.mp t.1).2 (mem_sdiff.mp t.2).2
    exact l ((mem_insert.mp r).resolve_left j)
  have t1 : Disjoint f.T R := disjoint_left.mpr (fun x i =>
    no _ (.inl (f.middle i)) (fun e => disjoint_left.mp f.apart i (mem_union_right _ (e.symm ▸ hv)))
      (fun j => disjoint_left.mp f.apart i (mem_union_left _ j)))
  have t2 : Disjoint g.T R := disjoint_left.mpr (fun x i =>
    no _ (.inr (g.middle i)) (fun e => vo (e ▸ i)) (disjoint_right.mp k.clean (g.middle i)))
  have bn : b ∉ R := by
    intro i
    have h := (mem_union.mp (sub i)).resolve_left (notMem_erase b _)
    exact (mem_sdiff.mp (mem_inter.mp k.bo).1).2 ((insert_subset (f.wing hv) f.tri) h)
  obtain ⟨w,wi,ws,wu⟩ := spare f.triangle.card_eq s u
  have wb : w ∉ R := by
    have wo := (mem_sdiff.mp (mem_inter.mp k.ao).1).2
    have wa : w ≠ a := fun e => wo (e ▸ f.tri wi)
    have wv : w ≠ v := fun e => disjoint_left.mp f.separate wi (e.symm ▸ hv)
    have wx : w ∉ X := fun i => wu (mem_singleton.mp (xu i))
    have ww : w ∉ outer f g := fun i => (mem_sdiff.mp (mem_inter.mp i).1).2 (f.tri wi)
    simp [R,ws,wv,wa,wx,ww]
  have bw : b ≠ w := fun e => (mem_sdiff.mp (mem_inter.mp k.bo).1).2 (e.symm ▸ f.tri wi)
  obtain ⟨h,h0,gh⟩ := restore_one (R := R) m hc bn wb bw k.by'.symm (f.touch w wi)
  have away : Disjoint B (insert y R) := by
    refine disjoint_left.mpr (fun x i j => ?_)
    have h1 := disjoint_left.mp k.other i
    rcases mem_insert.mp j with rfl|j
    · exact h1 f.tip_y
    exact no _ (.inr (g.tri i)) (fun e => h1 (e.symm ▸ f.wing hv))
      (disjoint_right.mp k.clean (g.tri i)) j
  obtain ⟨r,i,_,_⟩ := spare g.triangle.card_eq z z
  obtain ⟨c',h1,gc'⟩ := g.restore_y m gh i (fun _ j _ => disjoint_left.mp away j)
  have first : Disjoint f.T (insert z (insert y R)) :=
    disjoint_insert_right.mpr ⟨fun j => k.sz (f.middle j),disjoint_insert_right.mpr ⟨f.yT,t1⟩⟩
  have second : Disjoint g.T (insert z (insert y R)) :=
    disjoint_insert_right.mpr ⟨g.yT,disjoint_insert_right.mpr ⟨fun j => k.sy (g.middle j),t2⟩⟩
  obtain ⟨r',h2,gr⟩ := greedy_set m gc' second g.centre.size (U := insert b B) (by
    intro x j
    rcases mem_insert.mp j with rfl|j
    · exact k.r.hit k.rb
    exact fun _ m => (g.centre.full _ m _ (mem_union_left _ j)).symm)
  have bt := disjoint_right.mp f.dis_base (mem_inter.mp k.bo).1
  have next := disjoint_union_right.mpr ⟨first,disjoint_insert_right.mpr
    ⟨bt,(k.other.symm.mono_left f.middle)⟩⟩
  obtain ⟨d,h3,gd⟩ := greedy_set m gr next f.centre.size k.across
  have tf : Disjoint f.T g.T := disjoint_left.mpr (fun _ j l => (k.across _ l _ j).ne rfl)
  apply finish_all m gd (arm.next (by
    exact ((subset_insert ..).trans (subset_insert ..)).trans
      (subset_union_left.trans subset_union_left)) (fun x j => by
      rw [h3 _ (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem j))),
        h2 _ (mem_insert_of_mem (mem_insert_of_mem j)),
        h1 _ (mem_insert_of_mem j),h0 _ j])) (disjoint_union_right.mpr ⟨next,tf⟩) (by simp)
  intro x i
  by_cases j : x ∈ g.block
  · rcases mem_insert.mp j with rfl|j
    · simp
    rcases mem_union.mp j with j|j
    · exact mem_union_right _ j
    rcases mem_union.mp j with j|j
    · exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem j))
    exact ((mem_sdiff.mp i).2 (k.take j)).elim
  by_cases xb : x = b
  · simp [xb]
  have ox : x ∈ outer f g := mem_inter.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,j⟩⟩
  have xr : x ∈ R := by
    by_cases xa : x = a
    · simp [R,xa]
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ox,by simp [xa,xb]⟩))
  exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem xr)))

end BK9.V3.Direct
