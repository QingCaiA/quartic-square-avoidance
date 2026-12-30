import Quartic.CountFan
namespace Quartic.Fan
open Finset
variable {V : Type} {g : V → V → Prop} {x i j k p r a b z u v t : V} {q : ℕ}

def NoK4At (g : V → V → Prop) (x : V) :=
  ∀ ⦃i j k⦄, g x i → g x j → g x k → g i j → g i k → ¬g j k

variable [Fintype V]

theorem noTriangle (s : Simple g) (d : AtMost g 4) (nt : Unique g)
    (nc : NoK4At g x) (six : (angles g x).card = 12)
    (gi : g x i) (gj : g x j) (ij : g i j) : False := by
  obtain ⟨k,gk,ik,kj⟩ := (spokes s d nt six gi).2.2 j ⟨ij,away s gi,away s gj⟩
  obtain ⟨u,w⟩ := (saturated d six).2 gi gj (away s ij).symm
  have ku : k ≠ u := by
    rintro rfl; exact nc gi gj gk ij w.first w.second
  obtain ⟨a,f⟩ := (saturated d six).2 gj gk (away s kj)
  rcases exhaust d (s.2 _ _ gj) (s.2 _ _ ij) (s.2 _ _ kj) w.second
    (away s gi).symm (away s gk).symm w.out.symm ik (away s w.first).symm ku f.first
    with y|y|y|y
  · exact f.out y
  · subst a
    exact ku (nt w.ne (s.2 _ _ gi) (s.2 _ _ gj) (s.2 _ _ f.second) (s.2 _ _ kj)
      w.first w.second (away s gk).symm w.out.symm)
  · subst a;exact s.1 _ f.second
  subst a
  exact (away s kj) (nt w.out.symm gi (s.2 _ _ w.first) gj (s.2 _ _ w.second)
    gk (s.2 _ _ f.second) w.ne ik)

theorem singleton (s : Simple g) (d : AtMost g 4) (nt : Unique g) (lim : Limit g)
    (six : (angles g x).card = 12) (gi : g x i) (e : Box g x i p z t)
    (f : Box g x i a b u) :
    b = z ∧ ((a = p ∧ u = t) ∨ (a = t ∧ u = p)) := by
  classical
  obtain ⟨c1,c2,ray⟩ := spokes s d nt six gi
  have ct := lim x i gi c1
  let T := (nb g i).erase x
  have card : T.card = 3 := by unfold T; rw [card_erase_of_mem (nb_mem.mpr (s.2 _ _ gi)),c2]
  let L := T.image (fun y => (x,y)) ∪ T.image (fun y => (y,x))
  have sz : L.card = 6 := by
    have dis : Disjoint (T.image fun y => (x,y)) (T.image fun y => (y,x)) := by
      rw [disjoint_left]
      intro o n m
      obtain ⟨k,w,rfl⟩ := mem_image.mp n
      obtain ⟨l,_,h⟩ := mem_image.mp m
      exact (mem_erase.mp w).1 (congrArg Prod.snd h).symm
    unfold L
    rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card]
  have sub : L ⊆ angles g i := by
    have member {v} (m : v ∈ T) : ∃ k, Wing g i x v k := by
      have y := nb_mem.mp (mem_of_mem_erase m)
      obtain ⟨k,h,o,b'⟩ := ray v ⟨y,away s gi,(mem_erase.mp m).1⟩
      exact ⟨k,s.2 _ _ gi,y,h,s.2 _ _ b',(mem_erase.mp m).1.symm,o.symm⟩
    intro o y
    rcases mem_union.mp y with n|n <;> obtain ⟨k,w,rfl⟩ := mem_image.mp n <;>
      obtain ⟨l,h⟩ := member w
    · exact angle.mpr ⟨_,h⟩
    exact angle.mpr ⟨_,h.rev⟩
  have outside {m n l} (w : Box g x i m n l) : (m,l) ∈ angles g i \ L := by
    refine mem_sdiff.mpr ⟨angle.mpr
      ⟨n,w.ab.1,s.2 _ _ w.va.1,w.bu.1,s.2 _ _ w.uv.1,w.bv,w.au.symm⟩,?_⟩
    intro h
    rcases mem_union.mp h with r'|r' <;> obtain ⟨y,_,a'⟩ := mem_image.mp r'
    · exact w.ab.2.2 (congrArg Prod.fst a').symm
    exact w.va.2.1 (congrArg Prod.snd a').symm
  have eq : ({(p,t),(t,p)} : Finset (V × V)) = angles g i \ L := by
    apply eq_of_subset_of_card_le
    · intro o n
      rcases mem_insert.mp n with rfl|m
      · exact outside e
      rw [mem_singleton.mp m]
      exact outside ((e.rev s).rot)
    rw [card_sdiff sub,card_pair (show (p,t) ≠ (t,p) from fun z' => e.bv (congrArg Prod.fst z'))]
    omega
  have z' := outside f
  rw [←eq] at z'
  have uniq : ∀ a b u, Box g x i a b u → a = p → u = t → b = z := by
    rintro _ _ _ w rfl rfl
    exact nt w.bv (s.2 _ _ w.ab.1) w.va.1 w.bu.1 (s.2 _ _ w.uv.1)
      e.bu.1 (s.2 _ _ e.uv.1) w.au e.au
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at z'
  rcases z' with h|h
  · exact ⟨uniq _ _ _ f h.1 h.2,.inl h⟩
  exact ⟨uniq _ _ _ ((f.rev s).rot) h.2 h.1,.inr h⟩

theorem sixFull (s : Simple g) (d : AtMost g 4) (nt : Unique g)
    (nc : NoK4At g x) (lim : Limit g) (six : (angles g x).card = 12) : Full g x :=
  ⟨⟨hub s nt (fun {_ _} => noTriangle s d nt nc six),
    fun {_ _ _ _ _ _ _} => singleton s d nt lim six⟩,
    d,nt,fun {_ p} gi => (spokes s d nt six gi).2.2 p⟩

theorem eraseSix (s : Simple g) (d : AtMost g 4) (nt : Unique g)
    (nc : NoK4At g x) (lim : Limit g) (six : (angles g x).card = 12) (hq : 25 ≤ q) :
    Free g q ↔ Free (dropAt g x) q :=
  delete (sixFull s d nt nc lim six) hq

end Quartic.Fan
