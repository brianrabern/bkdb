import DirectFinish

/-! # XIV §3. The low four, including both twin cases. -/
namespace BK9.V3.Direct.Frame
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A L : Finset V} {q y s v a b u : V} {f : Frame G A q y}

theorem Twin.end_nine (t : f.Twin) (m : Minimum G) (lo : L ⊆ f.base)
    (cl : CliqueOn G L) (eq : f.E q = {a,b}) (sub : f.E q ⊆ L)
    (yy : ∀ x ∈ L, x ∉ f.E q → G.Adj y x)
    (hs : s ∈ A) (hv : v ∈ f.B) (hu : u ∈ f.B)
    {c : V → ℕ} (g : Saved G (f.base \ L) c s v a u) : False := by
  obtain ⟨X,xu,good,sv,w,wi,aw⟩ := g.use
  let R := (f.base \ L) ∪ {s,v,a} ∪ X
  have ai : a ∈ f.E q := by simp [eq]
  have bi : b ∈ f.E q := by simp [eq]
  have ne : a ≠ b := by
    intro e
    have := f.pair q f.tip
    simp [eq,e] at this
  have xb : X ⊆ f.B := xu.trans (singleton_subset_iff.mpr hu)
  have ab := lo (sub ai)
  have bb := lo (sub bi)
  have so : s ∉ f.base := disjoint_left.mp f.dis_wing (mem_union_left _ hs)
  have vo : v ∉ f.base := disjoint_left.mp f.dis_wing (mem_union_right _ hv)
  have dj : Disjoint f.T R := by
    refine disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨f.dis_base.mono_right sdiff_subset,?_⟩,f.apart.mono_right (xb.trans subset_union_right)⟩
    exact disjoint_insert_right.mpr ⟨disjoint_right.mp f.apart (mem_union_left _ hs),
      disjoint_insert_right.mpr ⟨disjoint_right.mp f.apart (mem_union_right _ hv),
        disjoint_singleton_right.mpr (disjoint_right.mp f.dis_base ab)⟩⟩
  have out (z) (k : z ∈ f.base) (j : z ∉ f.base \ L) (n : z ≠ a) : z ∉ R := by
    intro h
    rcases mem_union.mp h with l | l
    · have i := (mem_union.mp l).resolve_left j
      simp only [mem_insert,mem_singleton] at i
      exact i.elim (fun e => so (e ▸ k)) (fun p => p.elim (fun e => vo (e ▸ k)) n)
    exact disjoint_left.mp f.dis_wing (mem_union_right _ (xb l)) k
  have bo := out b bb (by simp [sub bi]) ne.symm
  have yo : y ∉ R := by
    have ya : y ≠ a := fun e => f.off_y (e.symm ▸ ab)
    have ys : y ≠ s := fun e => f.yA (e ▸ hs)
    have yv : y ≠ v := fun e => f.yB (e ▸ hv)
    have yx : y ∉ X := fun e => f.yB (xb e)
    simp [R,f.off_y,ya,ys,yv,yx]
  let D := L \ f.E q
  have hD : D ⊆ f.base := sdiff_subset.trans lo
  obtain ⟨d,old,gd⟩ := restore (R := R) (T := D) m good (by
    intro z i _
    obtain ⟨l,k⟩ := mem_sdiff.mp i
    have zb : z ≠ b := fun e => k (e.symm ▸ bi)
    have by' : b ≠ y := fun e => f.off_y (e ▸ bb)
    have bn : b ∉ D := fun h => (mem_sdiff.mp h).2 bi
    have yn : y ∉ D := fun h => f.off_y (hD h)
    exact ⟨{b,y},by rw [card_pair by'],by simp [bo,yo,bn,yn],
      by simp [cl z l b (sub bi) zb,(yy _ l k).symm]⟩)
  have dj' := disjoint_union_right.mpr ⟨dj,f.dis_base.mono_right hD⟩
  obtain ⟨e,keep,ge⟩ := t.restore_contact m gd dj' bi
  let U := insert b (R ∪ D)
  have ua (z) (j : z ∈ R) : z ∈ U := mem_insert_of_mem (mem_union_left _ j)
  have ub : f.base ⊆ U := by
    intro z i
    by_cases j : z ∈ L
    · by_cases k : z ∈ f.E q
      · rw [eq,mem_insert,mem_singleton] at k
        rcases k with rfl | rfl
        · exact ua _ (by simp [R])
        · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨j,k⟩))
    exact ua _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨i,j⟩)))
  have small : U ⊆ f.base ∪ (insert s f.B) := by
    refine insert_subset (mem_union_left _ bb) (union_subset ?_ (hD.trans subset_union_left))
    refine union_subset (union_subset (sdiff_subset.trans subset_union_left) ?_)
      (xb.trans ((subset_insert ..).trans subset_union_right))
    exact insert_subset (by simp) (insert_subset (by simp [hv]) (singleton_subset_iff.mpr
      (mem_union_left _ ab)))
  obtain ⟨r,stay,gr⟩ := f.restore_y (R := U) m ge hs (by
    intro x i n j
    have k := (mem_union.mp (small j)).resolve_left
      (disjoint_left.mp f.dis_wing (mem_union_left _ i))
    exact disjoint_left.mp f.separate i ((mem_insert.mp k).resolve_left n))
  have rc (z) (h : z ∈ R) : r z = c z :=
    (stay _ (ua _ h)).trans ((keep _ (mem_union_left _ h)).trans (old _ h))
  have si : s ∈ R := by simp [R]
  have vi : v ∈ R := by simp [R]
  have ir : a ∈ R := by simp [R]
  have wr : w ∈ R := (mem_insert.mp wi).elim (fun e => e.symm ▸ si) (mem_union_right _)
  have wing : w ∈ A ∪ f.B :=
    (mem_insert.mp wi).elim (fun e => mem_union_left _ (e.symm ▸ hs))
      (fun h => mem_union_right _ (xb h))
  obtain ⟨_,_,done⟩ := f.finish_repeat m gr
    (disjoint_insert_right.mpr ⟨f.yT,disjoint_insert_right.mpr
      ⟨disjoint_right.mp f.dis_base bb,dj'⟩⟩) hs hv
    (mem_insert_of_mem (ua _ si)) (mem_insert_of_mem (ua _ vi))
    (by rw [rc _ si,rc _ vi,sv]) ai (mem_insert_of_mem (ua _ ir))
    wing (mem_insert_of_mem (ua _ wr)) (by rw [rc _ ir,rc _ wr,aw])
  apply no_good m.childMinimal
  apply done.mono
  intro x i
  by_cases j : x ∈ f.block
  · rcases mem_insert.mp j with rfl | h
    · exact mem_union_left _ (mem_insert_self ..)
    exact mem_union_right _ (by rw [union_comm]; exact h)
  exact mem_union_left _ (mem_insert_of_mem (ub (mem_sdiff.mpr ⟨i,j⟩)))

theorem Twin.nine (t : f.Twin) (m : Minimum G) (lo : L ⊆ f.base) (n : L.card = 4)
    (cl : CliqueOn G L) (sub : f.E q ⊆ L)
    (yy : ∀ x ∈ L, x ∉ f.E q → G.Adj y x)
    (sa : ∀ x ∈ L, ∀ s ∈ A, ¬ G.Adj s x) : False := by
  obtain ⟨a,b,ab,eq,le⟩ : ∃ a b, a ≠ b ∧ f.E q = {a,b} ∧ degIn G f.B a ≤ 1 := by
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (f.pair _ f.tip)
    have i : a ∈ f.E q := by simp [eq]
    have j : b ∈ f.E q := by simp [eq]
    rcases t.choose m i j (cl _ (sub i) _ (sub j) ne) with h | h
    · exact ⟨a,b,ne,eq,h⟩
    exact ⟨b,a,ne.symm,eq.trans (pair_comm a b),h⟩
  have ai : a ∈ f.E q := by simp [eq]
  have al := sub ai
  have miss := le_card_sdiff (anchors G f.B a) f.B
  rw [t.three] at miss
  unfold degIn at le
  obtain ⟨v,i,u,j,vu⟩ := one_lt_card.mp (show 1 < (f.B \ anchors G f.B a).card by omega)
  obtain ⟨hv,va⟩ := mem_sdiff.mp i
  obtain ⟨hu,ua⟩ := mem_sdiff.mp j
  obtain ⟨s,hs,sv⟩ := f.cross v hv
  let R := f.base \ L
  have out (x) (h : x ∈ A ∪ f.B) : x ∉ R := fun k =>
    disjoint_left.mp f.dis_wing h (mem_sdiff.mp k).1
  have off (x) (h : x ∈ A ∪ f.B) : x ≠ a := fun e =>
    disjoint_left.mp f.dis_wing h (e.symm ▸ lo al)
  have costo : degIn G R a ≤ 4 := by
    have dj : Disjoint f.T (L.erase a) := f.dis_base.mono_right ((erase_subset ..).trans lo)
    have x := deleted_neighbors (G := G) (A := f.T ∪ L.erase a) (z := a) (S := R) m (by
      intro z l
      obtain ⟨k,h⟩ := mem_sdiff.mp l
      exact mem_sdiff.mpr ⟨mem_univ _,fun w => (mem_union.mp w).elim
        (disjoint_right.mp f.dis_base k) (fun r => h (mem_erase.mp r).2)⟩)
      (fun _ h => (mem_union.mp h).elim (t.hit ai _)
        (fun k => cl _ al _ (mem_erase.mp k).2 (mem_erase.mp k).1.symm))
    rw [card_union_of_disjoint dj,t.two,card_erase_of_mem al,n] at x
    omega
  have su : s ≠ u := fun e => disjoint_left.mp f.separate hs (e.symm ▸ hu)
  have ns := off _ (mem_union_left _ hs)
  have nv := off _ (mem_union_right _ hv)
  have nu := off _ (mem_union_right _ hu)
  obtain ⟨c,g⟩ := unjoined (R := R) m (out _ (mem_union_left _ hs))
    (out _ (mem_union_right _ hv)) (show a ∉ R by simp [R,al]) (out _ (mem_union_right _ hu))
    (fun e => disjoint_left.mp f.separate hs (e.symm ▸ hv)) nu.symm
    (by simp [ns.symm,nv.symm,su.symm,vu.symm]) sv
    (fun e => ua (mem_anchors.mpr ⟨hu,e⟩)) (sa a al _ hs)
    (fun e => va (mem_anchors.mpr ⟨hv,e.symm⟩)) (f.left_cost m hs sdiff_subset)
    (f.right_cost m hv sdiff_subset) costo (f.right_cost m hu sdiff_subset)
  exact t.end_nine m lo cl eq sub yy hs hv hu g

end BK9.V3.Direct.Frame
