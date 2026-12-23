import BK9.Exchange

/-! # The price of a failed exchange

Write c = 2g+1 and L = m-g. Charge an edge to Z by c-1 minus the
surplus of Z. One failed exchange then supplies at least c(L-r-1)
units, where r bounds the contacts of the second endpoint.
-/
namespace BK9
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m g : ℕ} {A : Finset V} {R : Finset (Finset V)}

def rate (G : SimpleGraph V) [DecidableRel G.Adj] (m g : ℕ) (A' Z : Finset V) : ℕ :=
  2*g - surplus G m g A' Z

def charge (G : SimpleGraph V) [DecidableRel G.Adj] (m g : ℕ)
    (A : Finset V) (R : Finset (Finset V)) (x : V) : ℕ :=
  ∑ Z ∈ R, rate G m g (A \ cup R) Z * degIn G Z x

private theorem price_arith {c L d s e r t cost : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hl : L = 2*c + d)
    (hs : 2 ≤ s) (small : e ≤ c*s) (cap : e + 2 ≤ L+c)
    (obstruction : d*s + 2*c + t ≤ e+r)
    (paid : c*e ≤ cost + e + c*t) :
    c * (L - (r+1)) ≤ cost := by
  by_cases low : L ≤ r+1
  · rw [Nat.sub_eq_zero_of_le low, mul_zero]; omega
  have need : L - (r+1) + (r+1) = L := by omega
  have enough : c*L + e ≤ c*(d*s + 2*c) + c := by
    by_cases two : s = 2
    · subst s
      have := Nat.mul_le_mul_left c (show L+1 ≤ d*2 + 2*c by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · have h3 := Nat.mul_le_mul_left d (show 3 ≤ s by omega)
      have h := Nat.mul_le_mul_left c (show L + 2 + (d-1) ≤ d*s + 2*c by omega)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_two] at h
      have := Nat.mul_le_mul_right (d-1) hc
      rw [one_mul] at this
      omega
  have step := Nat.mul_le_mul_left c obstruction
  rw [Nat.mul_add, Nat.mul_add c e] at step
  have eq := congrArg (c * ·) need
  rw [Nat.mul_add, Nat.mul_add c r, Nat.mul_one] at eq
  omega

/-- If n missed vertices each supply c(L-r-1), they cover the excess p-L+1.
For a = c we use the extra bound p-L+2 ≤ r from the optimality comparison. -/
private theorem cover_arith {L c p a n r : ℕ}
    (hl : 2*c+1 ≤ L) (hp : L ≤ p) (pu : p ≤ L+c)
    (ha : a ≤ c) (hr : r < c) (many : p+r ≤ n+a+c)
    (tight : a = c → p+2 ≤ L+r) :
    (p+1-L) * (L*c) ≤ n * (c * (L-(r+1))) := by
  suffices h : (p+1-L) * L ≤ n * (L-(r+1)) by
    convert Nat.mul_le_mul_right c h using 1 <;> ring
  have eql : L-(r+1) + (r+1) = L := by omega
  by_cases eq : a = c
  · have := tight eq
    have h := Nat.mul_le_mul_right (r+1) (show p+1-L+r ≤ 2*r by omega)
    have k := Nat.mul_le_mul_left r (show 2*(r+1) ≤ L by omega)
    have b := Nat.mul_le_mul_right (L-(r+1)) (show p+1-L+r ≤ n by omega)
    have e := congrArg ((p+1-L+r) * ·) eql
    nlinarith
  · have h := Nat.mul_le_mul_right (r+1) (show p+1-L+(r+1) ≤ L by omega)
    have b := Nat.mul_le_mul_right (L-(r+1)) (show p+1-L+(r+1) ≤ n by omega)
    have e := congrArg ((p+1-L+(r+1)) * ·) eql
    nlinarith

namespace Choice
variable (hC : Choice G m g A R)
include hC

theorem price {u x : V} {r : ℕ} (hu : u ∈ A \ cup R)
    (hx : x ∈ priv G (A \ cup R) R u) (xu : x ≠ u)
    (fail : Block G m g (A \ cup R) R x r) :
    (2*g+1) * (m-g-(r+1)) ≤ charge G m g A R x := by
  obtain ⟨S,sub,hs,ob⟩ := fail
  have hm := hC.hG.hm
  have hg := hC.hG.hg
  have big := fun Z hZ => hC.adm.1 Z (sub hZ)
  have out : x ∉ cup S := fun h => (mem_priv.mp hx).1 (cup_mono sub h)
  have small := hC.hG.degIn_cup_le big out
  have cap := degIn_add_one_le (priv_adj hx xu).1 (fun h => (mem_sdiff.mp hu).2 (cup_mono sub h))
  have := hC.hG.deg x
  apply price_arith (d := m-5*g-2) (by omega) (by omega) (by omega) hs small (by omega)
    (t := ∑ Z ∈ S, surplus G m g (A \ cup R) Z) (by omega)
  have each : ∀ Z ∈ S, (2*g+1) * degIn G Z x ≤
      rate G m g (A \ cup R) Z * degIn G Z x + degIn G Z x +
        (2*g+1) * surplus G m g (A \ cup R) Z := by
    intro Z hz
    have bound := hC.hG.degIn_big_le (big Z hz) (v := x)
      (fun h => out (mem_cup.mpr ⟨Z,hz,h⟩))
    let t := surplus G m g (A \ cup R) Z
    have h := Nat.mul_le_mul_right (degIn G Z x) (show 2*g+1 ≤ 2*g-t+1+t by omega)
    have h' := Nat.mul_le_mul_right t bound
    change _ ≤ (2*g-t) * _ + _ + (2*g+1)*t
    nlinarith
  have h := sum_le_sum each
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← hC.hG.split_contacts big] at h
  have hsub := sum_le_sum_of_subset (f := fun Z => rate G m g (A \ cup R) Z * degIn G Z x) sub
  unfold charge
  omega


/-- Count the excess of a private set against its edges into selected cliques. -/
theorem private_charge {u : V} (hu : u ∈ A \ cup R) :
    ((priv G (A \ cup R) R u).card + 1 - (m-g)) * ((m-g)*(2*g+1)) ≤
      ∑ z ∈ priv G (A \ cup R) R u, charge G m g A R z := by
  have hm := hC.hG.hm
  have hg := hC.hG.hg
  have huR := (mem_sdiff.mp hu).2
  set P := priv G (A \ cup R) R u
  have hPR : ∀ w ∈ P, w ∉ cup R := fun w hw => (mem_priv.mp hw).1
  by_cases hp : m-g ≤ P.card
  case neg => rw [Nat.sub_eq_zero_of_le (by omega : P.card + 1 ≤ m-g),zero_mul]; omega
  have upper : P.card ≤ m+g+1 := by
    have sub : P ⊆ insert u (G.neighborFinset u) := by
      intro z hz
      by_cases e : z = u
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert_of_mem ((G.mem_neighborFinset u z).mpr (priv_adj hz e).1.symm)
    have := (card_le_card sub).trans (card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree] at this
    have := hC.hG.deg u
    omega
  have pay : ∀ (T : Finset V), T ⊆ P → ∀ a r : ℕ, a ≤ 2*g+1 → r < 2*g+1 →
      P.card+r ≤ T.card+a+(2*g+1) → (a = 2*g+1 → P.card+2 ≤ m-g+r) →
      (∀ z ∈ T, z ≠ u ∧ Block G m g (A \ cup R) R z r) →
      (P.card+1-(m-g)) * ((m-g)*(2*g+1)) ≤ ∑ z ∈ P, charge G m g A R z := by
    intro T sub a r ha hr many tight fail
    have bound := cover_arith (by omega) hp (by omega) ha hr many tight
    refine bound.trans (le_trans ?_ (sum_le_sum_of_subset (f := charge G m g A R) sub))
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun z hz => hC.price hu (sub hz) (fail z hz).1 (fail z hz).2
  -- `W = P ∩ (bigV G m g)`
  set W := P ∩ (bigV G m g) with hWdef
  have hWcard : degIn G (bigV G m g) u + P.card ≤ W.card + m + g + 1 := by
    have h1 : (P.erase u ∪ anchors G (bigV G m g) u).card ≤ m + g := by
      refine (card_le_card (t := anchors G univ u) ?_).trans
        ((degIn_univ (G := G) u).le.trans (hC.hG.deg u))
      intro t ht
      rcases mem_union.mp ht with h | h
      · obtain ⟨h1, h2⟩ := mem_erase.mp h
        exact mem_anchors.mpr ⟨mem_univ _, (priv_adj h2 h1).1.symm⟩
      · exact mem_anchors.mpr ⟨mem_univ _, (mem_anchors.mp h).2⟩
    have h2 : (P.erase u ∩ anchors G (bigV G m g) u).card ≤ W.card := by
      refine card_le_card ?_
      intro t ht
      obtain ⟨h1, h2⟩ := mem_inter.mp ht
      exact mem_inter.mpr ⟨mem_of_mem_erase h1, (mem_anchors.mp h2).1⟩
    have h3 := card_union_add_card_inter (P.erase u) (anchors G (bigV G m g) u)
    have huP : u ∈ P := mem_priv.mpr ⟨huR, Or.inl rfl⟩
    rw [card_erase_of_mem huP] at h3
    have h4 := card_pos.mpr ⟨u, huP⟩
    have h5 : (anchors G (bigV G m g) u).card = degIn G (bigV G m g) u := rfl
    omega
  by_cases mixed : u ∉ bigV G m g ∧ W.Nonempty
  case neg =>
    -- With no mixed exchange, both ends of every missed pair block singly.
    have single : ∀ z ∈ P, ∀ y ∈ P, z ≠ y → ¬ G.Adj z y →
        Block G m g (A \ cup R) R z 0 := by
      intro z hz y hy ne nadj
      have many : 2*g+1 < degIn G (cup R) z := by
        by_contra! few
        obtain ⟨-,zb,ub,-⟩ := (hC.pair hu hy hz ne.symm (fun e => nadj e.symm)).2 few
        exact mixed ⟨ub,z,mem_inter.mpr ⟨hz,zb⟩⟩
      have zb : z ∉ bigV G m g := fun h => many.not_ge (hC.e_le_of_big (hPR z hz) h)
      apply hC.singleton_block hu hz (priv_ne hy ne nadj) zb
      intro ub
      have empty : W.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
        (fun t => mixed ⟨ub,t⟩))
      have := degIn_mono (G := G) hC.cup_subset z
      omega
    have ncl : ¬ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b :=
      fun h => hp.not_gt (hC.priv_clique hu h)
    push Not at ncl
    obtain ⟨x,hx,y,hy,ne,nadj⟩ := ncl
    obtain ⟨S,sub,hs,ob⟩ := single x hx y hy ne nadj
    have contacts := mono_deg (G := G) sub x
    have twice := Nat.mul_le_mul_left (m-5*g-2) hs
    let T := P \ insert x (anchors G P x)
    have many : P.card ≤ T.card + 2*g + (2*g+1) := by
      have dis : Disjoint P (cup R) := Finset.disjoint_left.mpr hPR
      have step := (degIn_le_degree (G := G) (P ∪ cup R) x).trans (hC.hG.deg x)
      rw [degIn_union dis] at step
      have sz := card_sdiff_add_card_inter P (insert x (anchors G P x))
      have up := (card_le_card (inter_subset_right (s₁ := P))).trans
        (card_insert_le x (anchors G P x))
      have eq : (anchors G P x).card = degIn G P x := rfl
      unfold T
      omega
    refine pay T sdiff_subset (2*g) 0 (by omega) (by omega) many (by omega) ?_
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    have nx : z ≠ x := fun e => hn (mem_insert.mpr (.inl e))
    have miss : ¬ G.Adj z x := fun h => hn (mem_insert_of_mem (mem_anchors.mpr ⟨hz,h.symm⟩))
    exact ⟨priv_ne hx nx miss,single z hz x hx nx miss⟩
  obtain ⟨huB,w,hw⟩ := mixed
  -- facts about one `w ∈ W`
  have hwfacts : ∀ w ∈ W, ∃ Z, Big G m g Z ∧ w ∈ Z ∧ u ∉ Z ∧ (P ∩ Z).card ≤ 2 * g + 1 ∧
      degIn G (P \ insert u Z) w + degIn G (cup R) w ≤ 2 * g := by
    intro w hw
    obtain ⟨hwP, hwB⟩ := mem_inter.mp hw
    obtain ⟨Z, hZ, hwZ⟩ := mem_bigV.mp hwB
    have huZ : u ∉ Z := fun h => huB (mem_bigV.mpr ⟨Z, hZ, h⟩)
    have hwu : w ≠ u := fun h => huZ (h ▸ hwZ)
    have hdis := hC.disjoint_of_big hZ hwZ (hPR w hwP)
    refine ⟨Z, hZ, hwZ, huZ, ?_, ?_⟩
    · refine (card_le_card ?_).trans (hC.hG.degIn_big_le hZ huZ)
      intro t ht
      obtain ⟨h1, h2⟩ := mem_inter.mp ht
      exact mem_anchors.mpr ⟨h2, (priv_adj h1 (fun h => huZ (h ▸ h2))).1.symm⟩
    · have hd : Disjoint (P \ insert u Z) (cup R) := by
        rw [Finset.disjoint_left]
        exact fun t ht => hPR t (mem_sdiff.mp ht).1
      rw [← degIn_union hd]
      have hsub : insert u (anchors G (P \ insert u Z ∪ cup R) w) ⊆ G.neighborFinset w \ Z := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset w t).mpr (priv_adj hwP hwu).1, huZ⟩
        · obtain ⟨h1, h2⟩ := mem_anchors.mp ht
          refine mem_sdiff.mpr ⟨(G.mem_neighborFinset w t).mpr h2, ?_⟩
          rcases mem_union.mp h1 with h | h
          · exact fun h3 => (mem_sdiff.mp h).2 (mem_insert_of_mem h3)
          · exact Finset.disjoint_left.mp hdis h
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (by
        intro h
        rcases mem_union.mp (mem_anchors.mp h).1 with h | h
        · exact (mem_sdiff.mp h).2 (mem_insert_self _ _)
        · exact huR h)] at h1
      have h2 := hC.hG.out_le hZ hwZ
      have h3 := hZ.large
      have h4 : (anchors G (P \ insert u Z ∪ cup R) w).card =
        degIn G (P \ insert u Z ∪ cup R) w := rfl
      omega
  -- Take any big-clique member of P and count its missed partners.
  obtain ⟨Z,hZ,hwZ,huZ,hPZ,hout⟩ := hwfacts w hw
  have hwP := (mem_inter.mp hw).1
  let Q := P \ insert u Z
  let T := Q \ anchors G Q w
  have hQcard : P.card ≤ Q.card + (P ∩ Z).card + 1 := by
    have hsub : P ⊆ insert u (P ∩ Z) ∪ Q := by
      intro t ht
      by_cases h1 : t = u
      · exact mem_union_left _ (h1 ▸ mem_insert_self _ _)
      · by_cases h2 : t ∈ Z
        · exact mem_union_left _ (mem_insert_of_mem (mem_inter.mpr ⟨ht, h2⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, fun h => (mem_insert.mp h).elim h1 h2⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_insert_le u (P ∩ Z)
    omega
  have many : P.card + degIn G (cup R) w ≤ T.card + (P ∩ Z).card + (2*g+1) := by
    have e : T.card + degIn G Q w = Q.card :=
      card_sdiff_add_card_eq_card (filter_subset _ Q)
    unfold Q at e hQcard
    omega
  have miss : ∀ z ∈ T, z ∈ P ∧ z ≠ w ∧ ¬ G.Adj z w := by
    intro z hz
    obtain ⟨hQ,na⟩ := mem_sdiff.mp hz
    obtain ⟨hzP,out⟩ := mem_sdiff.mp hQ
    exact ⟨hzP,fun e => out (mem_insert_of_mem (e ▸ hwZ)),
      fun h => na (mem_anchors.mpr ⟨hQ,h.symm⟩)⟩
  refine pay T (fun z hz => (miss z hz).1) (P ∩ Z).card (degIn G (cup R) w)
    hPZ (by omega) many ?_ ?_
  · -- If Z already contains c members of P, there is no second big clique meeting P.
    intro tight
    have sub : W ⊆ P ∩ Z := by
      intro t ht
      refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
      by_contra nt
      obtain ⟨Y,hy,ty,-,-,out⟩ := hwfacts t ht
      have dis := hC.hG.big_disjoint hZ hy (fun e => nt (e ▸ ty))
      have large : (P ∩ Z).card ≤ degIn G (P \ insert u Y) t := by
        apply card_le_card
        intro v hv
        obtain ⟨vp,vz⟩ := mem_inter.mp hv
        have vb := mem_bigV.mpr ⟨Z,hZ,vz⟩
        have tv : t ≠ v := fun e => nt (e ▸ vz)
        have adj : G.Adj t v := by
          by_contra n
          have := (hC.pair hu (mem_inter.mp ht).1 vp tv n).2 (hC.e_le_of_big (hPR v vp) vb)
          exact this.1 (mem_inter.mp ht).2
        refine mem_anchors.mpr ⟨mem_sdiff.mpr ⟨vp,?_⟩,adj⟩
        exact fun h => (mem_insert.mp h).elim (fun e => huZ (e ▸ vz))
          (Finset.disjoint_left.mp dis vz)
      omega
    have := card_le_card sub
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨zp,zw,n⟩ := miss z hz
    obtain ⟨⟨S,hS,hs,ob⟩,rule⟩ := hC.pair hu zp hwP zw n
    have q := (rule (by omega)).2.2.2
    have := degIn_mono (G := G) ((cup_mono hS).trans hC.cup_subset) z
    have := Nat.mul_le_mul_left (m-5*g-2) hs
    omega
  · intro z hz
    obtain ⟨zp,zw,n⟩ := miss z hz
    exact ⟨priv_ne hwP zw n,(hC.pair hu zp hwP zw n).1⟩

end Choice
end BK9
