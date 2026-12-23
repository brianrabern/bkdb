import CrossCount

/-! # An omitted opposite five leaves exactly one member of the triple here -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}


private theorem unique_name (br : P.Best G r) (cs : P.With G r s)
    (h : P.has G s b D) (xd : x ∈ D)
    (only : ∀ i E, P.has G s i E → x ∈ E → i = b ∧ E = D)
    (same : ∀ i, P.key G r i w = P.key G r i x) :
    P.name G r w = some (!b,D) := by
  classical
  let f := fun p : Bool × Finset V => P.has G r (!p.1) p.2 ∧ w ∈ p.2
  have hit : D ∈ P.key G r b x := mem_key.mpr ⟨cs.transfer ⟨br.1,rfl⟩ h,xd⟩
  have hw : f (!b,D) := by
    simpa [f] using mem_key.mp ((same b).ge hit)
  have un : ∃! p, f p := by
    refine ⟨_,hw,?_⟩
    rintro ⟨i,E⟩ e
    have k : E ∈ P.key G r (!i) w := mem_key.mpr e
    obtain ⟨hasE,xe⟩ := mem_key.mp ((same _).le k)
    obtain ⟨eq,rfl⟩ := only _ _ (With.transfer ⟨br.1,rfl⟩ cs hasE) xe
    simp [← eq]
  unfold name
  rw [dite_eq_left un]
  exact congrArg some (un.unique un.exists.choose_spec hw)

private theorem triple_player (m : Reverse.Minimum G) (t : Triangle G Q D)
    (n : P.name G r w = some (b,D)) : P.Player G r w := by
  have wd := (name_spec n).2
  obtain ⟨F,sub,inc,size⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr wd)
    (show ({w} : Finset V).card ≤ 5 by simp) (show 5 ≤ D.card by rw [t.six.card_eq]; decide)
  have cl : G.IsNClique 5 F := ⟨fun _ u _ v => t.six.isClique (inc u) (inc v),size⟩
  have wf := singleton_subset_iff.mp sub
  exact ⟨b,D,n,fun _ h e => t.six.isClique wd h e.symm,F,inc,cl,wf,t.permits m inc cl wf⟩

theorem omitted (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (eq : P = required G s)
    (rx : Release G (s b) x) (ys : y ∈ s b) (bare : Bare G x y)
    (omitQ : ¬ P (!b) (carrier G (anchors G (s (!b)) x))) : P.Enough G r s b x := by
  let Q := anchors G (s (!b)) x
  have q := rx.face m cs.1
  have cx : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have no : ¬ required G s (!b) (carrier G Q) := eq ▸ omitQ
  unfold required at no
  rw [Bool.not_not] at no
  obtain ⟨_,R,a,six,le⟩ := not_not.mp no
  let K := carrier G R
  have dis := (cs.1 b).1.disj.mono a.sub q.sub
  have eight : carrier G Q ∪ K = R ∪ Q := by
    symm
    apply eq_of_subset_of_card_le (union_subset ((contained G R).trans subset_union_right)
      ((contained G Q).trans subset_union_left))
    rw [card_union_of_disjoint dis,a.four.card_eq,q.four.card_eq]
    exact le
  have xr : x ∈ R := by
    have mem : x ∈ carrier G Q ∪ K := mem_union_left _ (mem_carrier.mpr (.inr cx))
    rw [eight] at mem
    exact (mem_union.mp mem).resolve_right cx.outside
  have two : (K \ R).card = 2 := by
    rw [card_sdiff_of_subset (contained G _),six.card_eq,a.four.card_eq]
  obtain ⟨w,z,wz,pair⟩ := card_eq_two.mp two
  have ext {v} (h : v ∈ K \ R) : Completes G R v :=
    (mem_carrier.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
  have wr := ext (show w ∈ K \ R by rw [pair]; simp)
  have zr := ext (show z ∈ K \ R by rw [pair]; simp)
  have wq := opposite_mem cs.1 a xr wr
  have zq := opposite_mem cs.1 a xr zr
  have small : ¬ Large G x := by
    intro big
    have many : 3 ≤ (K \ R).card := (large_pair m big a.four q.four dis xr wq cx wr).2
    omega
  have p : Paired G R Q x w := ⟨a.four,q.four,dis,xr,wq,cx,wr,small⟩
  have d : Double G Q R w x z := ⟨p.flip m,zr,wz.symm⟩
  have t : Triangle G (insert x Q) K := by
    have h : K = insert z (insert w R) := read_support (d.supports m).2
    rw [h]
    exact d.triangle m zq
  have hasK : P.has G s b K := by
    refine ⟨?_,R,a,rfl⟩
    rw [eq]
    exact fun h => (by decide : (6:ℕ) ≠ 5) (six.card_eq.symm.trans h.1)
  have only (i E) (h : P.has G s i E) (xe : x ∈ E) : i = b ∧ E = K := by
    obtain ⟨mark,S,f,rfl⟩ := h
    by_cases e : i = b
    · subst i
      have xs : x ∈ S := (mem_carrier.mp xe).resolve_right fun c =>
        (cs.1 b).1.left _ (insert_subset rx.1 f.sub) (f.four.insert c)
      by_cases same : R = S
      · subst S; exact ⟨rfl,rfl⟩
      exact (no_extra m d zq f.four (common m cs.1 rx bare ys a xr wr f xs)
        (shared_three m cs.1 rx bare ys a xr f xs same)
        (Finset.disjoint_right.mp ((cs.1 b).1.disj.mono f.sub q.sub) zq)).elim
    have other : i = !b := Bool.eq_not_of_ne e
    subst i
    exact (omitQ ((rx.identify m cs.1 f xe) ▸ mark)).elim
  have xk := contained G R xr
  have nx := unique_name br cs hasK xk only (w := x) (fun _ => rfl)
  have px := triple_player m t nx
  have xt : x ∈ insert x Q ∩ K := mem_inter.mpr ⟨mem_insert_self ..,xk⟩
  refine enough_of_partners m br cs rx bare ys a xr ?_ (D := {x}) ?_
    (by rw [card_singleton,two]; decide)
  · intro v c same
    have n := unique_name br cs hasK xk only same
    exact (on_six m t xt px nx).mpr
      ⟨triple_player m t n,n,mem_insert_of_mem (opposite_mem cs.1 a xr c)⟩
  intro v vs e
  have mem := ((on_six m t xt px nx).mp e).2.2
  exact mem_singleton.mpr ((mem_insert.mp mem).resolve_right fun h =>
    Finset.disjoint_left.mp (cs.1 b).1.disj vs (q.sub h))

#print axioms omitted
end ThreeEdges.Support.Policy
