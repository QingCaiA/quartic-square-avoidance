import Quartic.Family
namespace Quartic
open Finset
variable {V C : Type} [DecidableEq V] [Fintype V] {r g : V → V → Prop}
  {F : Edge V → C} {A : Finset (Part V)} {q k w : ℕ} {W : V → Prop}

theorem family_width (u : Critical r q) (h : A ⊆ parts r F)
    (a : Family g k q A) (pos : 0 < q)
    (inW : ∀ M ∈ A, ∀ x ∈ support M, W x) (ord : OrderedBags g W w) :
    q < 4*w := by
  obtain ⟨M,i,B,b,c⟩ := bag_meet ord pos a.hard
    (fun _ j => (part_nonempty (h j)).2) inW a.connected
  obtain ⟨D,sz,m⟩ := stars_bound u.1 u.2.1 h B
  have cov (N : Part V) (j : N ∈ A) (o : Over support M N) : N ∈ D := by
    obtain ⟨x,f,t⟩ := c N j o
    exact m N j x f t
  obtain ⟨x,f⟩ := (part_nonempty (h i)).2
  have := a.hard.closed i D (cov M i ⟨x,f,f⟩) cov
  omega

/-- A small elimination width need only be certified on a region containing
all eligible tips. Neither the rest of the graph nor the order of a
connected component of the region is bounded. -/
theorem width_palette (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (contains : ∀ x, Tip g k x → W x) (ord : OrderedBags g W w) :
    Free g (max (palette (4*k)) (4*w)) := by
  by_contra no
  obtain ⟨_,_,_,_,u,A,h,a⟩ := encoded_family s d av hk (le_max_left _ _) no
  have pos := palette_room hk
  have f := family_width u h a (by omega)
    (fun M i x m => contains x (a.tips M i x m)) ord
  omega

theorem all_widths (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hq : palette (4*k) ≤ q) (no : ¬Free g q) :
    ∃ A, Family g k q A ∧ ∀ w, OrderedBags g (fun x => ∃ M ∈ A, x ∈ support M) w →
      q < 4*w := by
  obtain ⟨_,_,_,_,u,A,h,a⟩ := encoded_family s d av hk hq no
  have pos := palette_room hk
  exact ⟨A,a,fun _ ord => family_width u h a (by omega)
    (fun M i _ m => ⟨M,i,m⟩) ord⟩

omit [DecidableEq V] [Fintype V] in
private theorem nat_copies (a b : ℕ) : a • b = a*b := by
  induction a with
  | zero => simp
  | succ a ih => rw [succ_nsmul,ih,Nat.succ_mul]

theorem support_size (s : Simple g) (a : Family g k q A) {M : Part V} (i : M ∈ A) :
    (support M).card = M.card*2 := by
  have p : M.toSet.PairwiseDisjoint (fun e : Edge V => e) :=
    fun _ m _ n ne => a.matching M i _ m _ n ne
  have eq : ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := by
    apply sum_congr rfl
    intro e h
    obtain ⟨x,y,b,rfl⟩ := a.live M i _ h
    exact card_pair (sep s b)
  change (M.biUnion (fun e => e)).card = _
  rw [card_biUnion p]
  simpa only [sum_const,nat_copies] using eq

theorem family_area (s : Simple g) (u : Critical r q) (h : A ⊆ parts r F)
    (a : Family g k q A) (T : Finset V) (sub : ∀ M ∈ A, support M ⊆ T) :
    (q+1)*q ≤ 12*T.card := by
  classical
  have cap (x : V) : (A.filter fun M => x ∈ support M).card ≤ 4 := by
    obtain ⟨D,sz,m⟩ := stars_bound u.1 u.2.1 h {x}
    rw [card_singleton] at sz
    exact (card_le_card (show (A.filter fun M => x ∈ support M) ⊆ D from
      fun N i => m N (mem_filter.mp i).1 _ (mem_filter.mp i).2 (mem_singleton_self x))).trans sz
  have size (M : Part V) (i : M ∈ A) :
      ∑ x ∈ T, (if x ∈ support M then 1 else 0 : ℕ) = M.card*2 := by
    rw [← sum_filter,sum_const,nat_copies,Nat.mul_one]
    have eq : (T.filter fun x => x ∈ support M) = support M :=
      Finset.ext fun x => mem_filter.trans ⟨And.right,fun m => ⟨sub M i m,m⟩⟩
    rw [eq,support_size s a i]
  have upper : (∑ M ∈ A, ∑ x ∈ T, (if x ∈ support M then 1 else 0 : ℕ)) ≤ T.card*4 := by
    rw [sum_comm,← nat_copies,← sum_const]
    apply sum_le_sum
    intro x _
    rw [← sum_filter,sum_const,nat_copies,Nat.mul_one]
    exact cap x
  have lower : (∑ _M ∈ A, q) ≤
      ∑ M ∈ A, (∑ x ∈ T, (if x ∈ support M then 1 else 0 : ℕ))*3 := by
    apply sum_le_sum
    intro M i
    rw [size M i]
    have := a.size M i
    omega
  have triple (t : Part V → ℕ) : (∑ M ∈ A, t M * 3) = (∑ M ∈ A, t M)*3 := by
    simp only [show ∀ x : ℕ, x * 3 = x + x + x from by intro x; omega,sum_add_distrib]
  rw [sum_const,nat_copies,triple] at lower
  have : (q+1)*q ≤ A.card*q := Nat.mul_le_mul_right q a.count
  omega

theorem area_palette (s : Simple g) (d : AtMost g 4) (av : Avoidable g)
    (hk : 1 ≤ k) (hq : palette (4*k) ≤ q) (T : Finset V)
    (contains : ∀ x, Tip g k x → x ∈ T) (small : 12*T.card < (q+1)*q) :
    Free g q := by
  by_contra no
  obtain ⟨_,_,_,_,u,A,h,a⟩ := encoded_family s d av hk hq no
  exact (not_le_of_gt small) (family_area s u h a T
    fun M i x m => contains x (a.tips M i x m))

end Quartic

