import Branch.Hit

/-! Two marked cycles with the same edges off the hole. Adapted from lean-a021/Hyper/Returning, allowing different ambient families. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

variable {x y w t : V} {A B C F : Finset V} {J : Finset (Finset V)}

theorem neighbors (hC : Four E) (hl : OptSplit E x A B)
    (d : hdeg (inside E (insert x A)) x = 2) {u : V} (hu : u ∈ smark E x A) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ∈ smark E x A ∧ b ∈ smark E x A ∧
      ({u, a} : Finset V) ∈ E ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨a, b, hab, hau, hbu, ha, hb, hea, heb, hall⟩ :=
    markOf_pair (hC.wf_side _) (hl.1.not_hcol_side hC.ncol) (hC.sideOpt hl d) hu
  refine ⟨a, b, hab, hau, hbu, ha, hb, (mem_inside.mp hea).1, (mem_inside.mp heb).1,
    fun c hc hcA => ?_⟩
  rcases hall _ (mem_inside.mpr ⟨hc, pair_sub (smark_subset hu) hcA⟩) (by simp) with h | h
  · exact Or.inl (pair_right_inj' h.symm hau).symm
  · exact Or.inr (pair_right_inj' h.symm hbu).symm

/-- Given one neighbour `a` of a mark vertex `u` inside its side, the other neighbour. -/
theorem partner (hC : Four E) (hl : OptSplit E x A B)
    (d : hdeg (inside E (insert x A)) x = 2) {u a : V} (hu : u ∈ smark E x A)
    (ha : ({u, a} : Finset V) ∈ E) (haA : a ∈ insert x A) :
    ∃ b, b ≠ a ∧ b ≠ u ∧ b ∈ smark E x A ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨p, q, hpq, hpu, hqu, hp, hq, hep, heq, hall⟩ := neighbors hC hl d hu
  rcases hall a ha haA with h | h
  · refine ⟨q, fun hqa => hpq (h.symm.trans hqa.symm), hqu, hq, heq, fun c hc hcA => ?_⟩
    rw [h]
    exact hall c hc hcA
  · refine ⟨p, fun hpa => hpq (hpa.trans h), hpu, hp, hep, fun c hc hcA => ?_⟩
    rw [h]
    exact (hall c hc hcA).symm


theorem meet (g : Four E) (k : Four J) (p : OptSplit E x A B) (s : OptSplit J t C F)
    (d : hdeg (inside E (insert x A)) x = 2) (r : hdeg (inside J (insert t C)) t = 2)
    (e : inside J C = inside E A)
    (m : y ∈ smark E x A) (n : y ∈ smark J t C) (i : y ≠ x) (j : y ≠ t)
    (wA : w ∈ A) (xw : ({x,w} : Finset V) ∈ E) :
    w ∈ C ∧ ({t,w} : Finset V) ∈ J := by
  have wx : w ≠ x := fun v => p.1.notMem_left (v ▸ wA)
  have wM : w ∈ smark E x A :=
    smark_closed g p d xw (pair_sub (mem_insert_self ..) (mem_insert_of_mem wA))
      (by simp : x ∈ _) (self_mem_smark g p) (by simp)
  have h : w ∈ (smark E x A).erase x ∩ (smark J t C).erase t := by
    refine mark_both_nbrs (F := inside E (insert x A)) (h := x) (g.wf_side _)
      (p.1.not_hcol_side g.ncol) (g.sideOpt p d) (self_mem_smark g p)
      (fun _ z => (mem_erase.mp (mem_inter.mp z).1).2)
      (fun z => (mem_erase.mp (mem_inter.mp z).1).1 rfl)
      ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨i,m⟩,mem_erase.mpr ⟨j,n⟩⟩⟩ ?_
      (mem_inside.mpr ⟨xw,pair_sub (mem_insert_self ..) (mem_insert_of_mem wA)⟩) wx
    rintro a ha xa ⟨u,ua,um⟩ v va
    obtain ⟨l,z⟩ := mem_inside.mp ha
    have left : a ⊆ A := fun _ c => (mem_insert.mp (z c)).resolve_left (fun eq => xa (eq ▸ c))
    have l' : a ∈ inside J C := e.symm ▸ (mem_inside.mpr ⟨l,left⟩ : a ∈ inside E A)
    obtain ⟨l',z'⟩ := mem_inside.mp l'
    obtain ⟨a₁,a₂⟩ := mem_inter.mp um
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun eq => xa (eq ▸ va),
      smark_closed g p d l z ua (mem_erase.mp a₁).2 va⟩,
      mem_erase.mpr ⟨fun eq => s.1.notMem_left (eq ▸ z' va),
        smark_closed k s r l' (z'.trans (subset_insert ..)) ua (mem_erase.mp a₂).2 va⟩⟩
  obtain ⟨wt,z⟩ := mem_erase.mp (mem_inter.mp h).2
  have wc := (mem_insert.mp (smark_subset z)).resolve_left wt
  refine ⟨wc,?_⟩
  obtain ⟨a,b,ab,_,_,ma,mb,ea,eb,_⟩ := neighbors k s r z
  by_cases at' : a = t
  · rw [pair_comm,← at']
    exact ea
  by_cases bt : b = t
  · rw [pair_comm,← bt]
    exact eb
  have back (u) (mu : u ∈ smark J t C) (ut : u ≠ t) (wu : ({w,u} : Finset V) ∈ J) :
      ({w,u} : Finset V) ∈ inside E A := by
    rw [← e]
    exact mem_inside.mpr ⟨wu,pair_sub wc ((mem_insert.mp (smark_subset mu)).resolve_left ut)⟩
  obtain ⟨u,_,_,_,_,all⟩ := partner g p d wM (a := x) (by rwa [pair_comm]) (mem_insert_self ..)
  have ends (v) (h : ({w,v} : Finset V) ∈ inside E A) : v = u := by
    obtain ⟨q,m⟩ := mem_inside.mp h
    have va := m (by simp : v ∈ _)
    exact (all v q (mem_insert_of_mem va)).resolve_left (fun eq => p.1.notMem_left (eq ▸ va))
  exact False.elim (ab ((ends a (back _ ma at' ea)).trans (ends b (back _ mb bt eb)).symm))

end BK9.Branch
