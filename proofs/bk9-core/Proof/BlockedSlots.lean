import ThreePaired

/-! # The two residual lows after splitting a triangle, XV §4 -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T U : Finset V} {a b x y u v i j k : V} {E : V → Prop}

theorem ReservedOn.forced_end (slots : ReservedOn G S E)
    (hu : u ∈ lowPart G 4 S) (hv : v ∈ lowPart G 4 S) (uv : G.Adj u v)
    (su : SeesThree G S u a b x) (sv : SeesThree G S v i j k)
    (miss : ¬ G.Adj a b) : ¬ E x := by
  obtain ⟨c,hc,d,hd,e,ec,ed⟩ := slots.completion hu hv uv su sv
  simp only [mem_insert,mem_singleton] at hc hd
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    first | exact ec | exact ed | exact (miss e).elim | exact (miss e.symm).elim | exact (e.ne rfl).elim

namespace LowTriangle
variable [DecidableRel (reduced G S T x y).Adj]
    (d : LowTriangle G S T x y) (h : CriticalOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5)
    (t : LowTriangle (reduced G S T x y) (insert x (rest S T x y)) U a b) (xt : x ∈ U)
include d h cap t xt

/-- Each new tip sees one remaining row of the old triangle. -/
theorem old_row {w} (wh : HighAt G S w)
    (pick : ∀ z ∈ rest S T x y, G.Adj w z → (reduced G S T x y).Adj x z)
    (size : degIn G (rest S T x y) w = 2)
    (cluster : HighClusters G S) :
    ∃ u ∈ U, u ∈ rest S T x y ∧ G.Adj w u := by
  classical
  have join := d.reverse_join h
  obtain ⟨ha,hb⟩ := t.tip_high (d.critical h) (d.cap h cap)
  obtain ⟨ar,da⟩ := (d.reduced_high h cap).mp ha
  obtain ⟨br,db⟩ := (d.reduced_high h cap).mp hb
  have miss : ¬ G.Adj a b := mt (join.interior _ ar _ br).mpr t.missing
  have small : (anchors G (rest S T x y) w).card = 2 := size
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp small
  have wi := mem_anchors.mp (show i ∈ anchors G (rest S T x y) w by rw [eq]; simp)
  have wj := mem_anchors.mp (show j ∈ anchors G (rest S T x y) w by rw [eq]; simp)
  have part {z} (zr : z ∈ rest S T x y) (wz : G.Adj w z) : z = a ∨ z = b ∨ z ∈ U := by
    have mem : z ∈ anchors (reduced G S T x y) (insert x (rest S T x y)) x :=
      mem_anchors.mpr ⟨mem_insert_of_mem zr,pick _ zr wz⟩
    rw [t.neighbors xt] at mem
    simpa only [mem_insert] using (mem_erase.mp mem).2
  rcases part wi.1 wi.2 with rfl | rfl | m
  · rcases part wj.1 wj.2 with rfl | rfl | n
    · exact (ij rfl).elim
    · exact (miss (cluster _ _ _ da db wh ij wi.2.symm wj.2.symm)).elim
    · exact ⟨_,n,wj⟩
  · rcases part wj.1 wj.2 with rfl | rfl | n
    · exact (miss (cluster _ _ _ da db wh ij.symm wj.2.symm wi.2.symm)).elim
    · exact (ij rfl).elim
    · exact ⟨_,n,wj⟩
  · exact ⟨_,m,wi⟩

theorem no_old_split (cluster : HighClusters G S) (slots : ReservedOn G S E) : False := by
  classical
  have j := d.reverse_join h
  obtain ⟨ha,hb⟩ := t.tip_high (d.critical h) (d.cap h cap)
  obtain ⟨ar,da⟩ := (d.reduced_high h cap).mp ha
  obtain ⟨br,db⟩ := (d.reduced_high h cap).mp hb
  have miss : ¬ G.Adj a b := mt (j.interior _ ar _ br).mpr t.missing
  obtain ⟨dx,dy⟩ := d.tip_high h cap
  have ea := (j.split _ ar).mp (t.first _ xt).symm
  have eb := (j.split _ br).mp (t.second _ xt).symm
  have pa : PairedHigh G S a := ⟨da,ea.elim (fun e => ⟨_,dx,e.symm⟩) (fun e => ⟨_,dy,e.symm⟩)⟩
  have pb : PairedHigh G S b := ⟨db,eb.elim (fun e => ⟨_,dx,e.symm⟩) (fun e => ⟨_,dy,e.symm⟩)⟩
  have pair : PairedHigh G S x ∧ PairedHigh G S y := by
    rcases ea with e | e <;> rcases eb with f | f
    · exact (miss (cluster _ _ _ da db dx t.ne e.symm f.symm)).elim
    · exact ⟨⟨dx,_,da,e⟩,dy,_,db,f⟩
    · exact ⟨⟨dx,_,db,f⟩,dy,_,da,e⟩
    · exact (miss (cluster _ _ _ da db dy t.ne e.symm f.symm)).elim
  obtain ⟨_,_,sx,sy,_⟩ := d.degrees h (cap _ d.hx) (cap _ d.hy)
  obtain ⟨u,ut,ur,xu⟩ := d.old_row h cap t xt dx
    (fun _ hz e => (j.split _ hz).mpr (.inl e)) sx cluster
  obtain ⟨v,vt,vr,yv⟩ := d.old_row h cap t xt dy
    (fun _ hz e => (j.split _ hz).mpr (.inr e)) sy cluster
  have ne : u ≠ v := fun e => j.separate _ ur xu (e.symm ▸ yv)
  have uv := (j.interior _ ur _ vr).mp (t.clique _ ut _ vt ne)
  have low {w} (wt : w ∈ U) (wr : w ∈ rest S T x y) : w ∈ lowPart G 4 S :=
    mem_filter.mpr ⟨(mem_sdiff.mp wr).1,(j.deg_split_interior wr).trans (mem_filter.mp (t.low wt)).2⟩
  have su : SeesThree G S u a b x :=
    ⟨t.ne,fun e => j.x_out (e ▸ ar),fun e => j.x_out (e ▸ br),pa,pb,pair.1,
      (j.interior _ ur _ ar).mp (t.first _ ut).symm,
      (j.interior _ ur _ br).mp (t.second _ ut).symm,xu.symm⟩
  have sv : SeesThree G S v a b y :=
    ⟨t.ne,fun e => j.y_out (e ▸ ar),fun e => j.y_out (e ▸ br),pa,pb,pair.2,
      (j.interior _ vr _ ar).mp (t.first _ vt).symm,
      (j.interior _ vr _ br).mp (t.second _ vt).symm,yv.symm⟩
  exact (slots.mandatory d).elim
    (slots.forced_end (low ut ur) (low vt vr) uv su sv miss)
    (slots.forced_end (low vt vr) (low ut ur) uv.symm sv su miss)

end LowTriangle
end BK9.V3
