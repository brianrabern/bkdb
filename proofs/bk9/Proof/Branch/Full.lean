import Branch.Single

/-! Two reductions at the same tail. Adapted from lean-a021/Hyper/CliqueSingle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem tails_single_false (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V}
    (hS : tails E Q = {w}) : False := by
  obtain ⟨hwr, hw6, a, b, hab, ha6, hb6, cfga, cfgb⟩ := b2_partA hM hK6 hQc hQ hQr hS
  obtain ⟨K₁, hK₁c, hK₁, hK₁r, -, s, hK₁a⟩ := b2_reduce cfga hK6 IH
  obtain ⟨K₂, hK₂c, hK₂, hK₂r, hK₂Y, t, hK₂b⟩ := b2_reduce cfgb hK6 IH
  obtain ⟨y₁,y₂,y₃,m,n,o,u,v,r⟩ := two_lt_card_iff.mp (show
    2 < (K₁.filter fun y => ({w,y} : Finset V) ∈ E).card by omega)
  simp only [mem_filter] at m n o
  have hy : ∃ y ∈ K₁, ({w, y} : Finset V) ∈ E ∧ hdeg E y = 5 := by
    by_contra h
    have hh (i) (l : i ∈ K₁ ∧ ({w,i} : Finset V) ∈ E) : High E i ∧ OAdj E w i :=
      ⟨⟨(hK₁r i l.1).1,(rem_deg hM (hK₁r i l.1).1).resolve_left
       (fun f => h ⟨i,l.1,l.2,f⟩)⟩,(hK₁r i l.1).2.2.symm,l.2⟩
    exact hM.chain.two ⟨hwr,hw6⟩ (hh _ m).1 (hh _ n).1 (hh _ o).1
      (hh _ m).2 (hh _ n).2 (hh _ o).2 u v r
  have haQ := cfga.haQ
  have hbQ := cfgb.haQ
  obtain ⟨y, hy, hwy, hy5⟩ := hy
  have hyQ := (hK₁r y hy).2.1
  have hyw := (hK₁r y hy).2.2
  have hyK₂ : y ∈ K₂ := hK₂Y y hyQ hwy
  have high (z : V) (hz : z ∈ K₂) (hwz : ({w,z} : Finset V) ∉ E) :
      High E z ∧ OAdj E z a ∧ OAdj E z b := by
    have hzy : z ≠ y := by
      intro h
      rw [h] at hwz
      exact hwz hwy
    have hyz : ({y, z} : Finset V) ∈ E := hK₂ y hyK₂ z hz hzy.symm
    -- all edges through `y`
    have hSy : y ∉ insert w (K₁.erase y) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hyw, fun h => h.1 rfl⟩
    have hSE : ∀ k ∈ insert w (K₁.erase y), ({y, k} : Finset V) ∈ E := by
      intro k hk
      rcases mem_insert.mp hk with hk | hk
      · rw [hk, pair_comm]
        exact hwy
      · exact hK₁ y hy k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
    have hSc : (insert w (K₁.erase y)).card = 5 := by
      have h1 : w ∉ K₁.erase y := fun h => (hK₁r w (mem_erase.mp h).2).2.2 rfl
      have h2 := card_insert_of_notMem h1
      have h3 := card_erase_of_mem hy
      omega
    obtain ⟨k, hk, hkeq⟩ := b2_star_eq hSy hSE (by rw [hSc, hy5]) hyz (by simp)
    have hzk : z = k := b2_pair_inj hzy hkeq
    have hzK₁ : z ∈ K₁ := by
      rw [← hzk] at hk
      rcases mem_insert.mp hk with h | h
      · exact absurd h (hK₂r z hz).2.2
      · exact (mem_erase.mp h).2
    have hzQ := (hK₂r z hz).2.1
    have haz : ({a, z} : Finset V) ∈ E := (hK₁a z hzK₁).resolve_left hwz
    have hbz : ({b, z} : Finset V) ∈ E := (hK₂b z hz).resolve_left hwz
    have hza : z ≠ a := fun h => hzQ (h ▸ haQ)
    have hzb : z ≠ b := fun h => hzQ (h ▸ hbQ)
    have hza' : ({z, a} : Finset V) ∈ E := by
      rw [pair_comm]
      exact haz
    have hzb' : ({z, b} : Finset V) ∈ E := by
      rw [pair_comm]
      exact hbz
    -- six edges through `z`
    have hS'z : z ∉ insert a (insert b (K₁.erase z)) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hza, hzb, fun h => h.1 rfl⟩
    have hS'E : ∀ k ∈ insert a (insert b (K₁.erase z)), ({z, k} : Finset V) ∈ E := by
      intro k hk
      rcases mem_insert.mp hk with hk | hk
      · rw [hk]
        exact hza'
      · rcases mem_insert.mp hk with hk | hk
        · rw [hk]
          exact hzb'
        · exact hK₁ z hzK₁ k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
    have hS'c : (insert a (insert b (K₁.erase z))).card = 6 := by
      have h1 : b ∉ K₁.erase z := fun h => (hK₁r b (mem_erase.mp h).2).2.1 hbQ
      have h2 : a ∉ insert b (K₁.erase z) := by
        intro h
        rcases mem_insert.mp h with h | h
        · exact hab h
        · exact (hK₁r a (mem_erase.mp h).2).2.1 haQ
      have h3 := card_insert_of_notMem h2
      have h4 := card_insert_of_notMem h1
      have h5 := card_erase_of_mem hzK₁
      omega
    have h6 := b2_star_le hS'z hS'E
    have h6' := hM.deg6 z (hK₂r z hz).1
    have hz6 : hdeg E z = 6 := by omega
    exact ⟨⟨(hK₂r z hz).1,hz6⟩,⟨hza,hza'⟩,hzb,hzb'⟩
  have sum := card_filter_add_card_filter_not (s := K₂) (fun y => ({w,y} : Finset V) ∈ E)
  obtain ⟨z,hz,q,hq,ne⟩ := one_lt_card.mp (show
    1 < (K₂.filter fun y => ({w,y} : Finset V) ∉ E).card by omega)
  simp only [mem_filter] at hz hq
  obtain ⟨zh,za,zb⟩ := high _ hz.1 hz.2
  obtain ⟨_,qa,qb⟩ := high _ hq.1 hq.2
  exact hM.chain.fan zh ⟨hQr _ haQ,ha6⟩ ⟨hQr _ hbQ,hb6⟩ za zb
    ⟨hab,hQ _ haQ _ hbQ hab⟩ ⟨ne.symm,hK₂ _ hq.1 _ hz.1 ne.symm⟩ qa qb

theorem singleton (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ w, tails E Q = {w} := by
  apply card_eq_one.mp
  have p := tails_card_le_one hM hK6 IH hQc hQ hQr
  have q := card_pos.mpr (tails_nonempty hM hQc hQ hQr)
  omega

theorem no_five (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) : False := by
  obtain ⟨_,eq⟩ := singleton hM hK6 IH hQc (hM.patch hQ hQr (by omega)) hQr
  exact tails_single_false hM hK6 IH hQc hQ hQr eq

end BK9.Branch
