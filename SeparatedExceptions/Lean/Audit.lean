import Quartic
import Lean
open Lean
set_option pp.funBinderTypes true

#print Quartic.Simple
#print Quartic.AtMost
#print Quartic.Degree
#print Quartic.Proper
#print Quartic.Safe
#print Quartic.Free
#print Quartic.Avoidable
#print Quartic.PositiveFour
#print Quartic.Triple.Rich
#print Quartic.B1.AllPoles
#print Quartic.B1.Aligned
#print Quartic.Neon.Poor
#print Quartic.Neon.Spaced
#print Quartic.Neon.Steps
#print Quartic.Pack.Stable
#print Quartic.Pack.base
#print Quartic.Pack.Ready
#print Quartic.Pack.Special
#print Quartic.Six.Local
#print Quartic.Six.scope
#print Quartic.Corridor.Link
#print Quartic.Corridor.Filled
#print Quartic.Pack.Eight.G
open Quartic
example : ∀ (V : Type) [Fintype V] (g : V → V → Prop), Simple g → AtMost g 4 →
    (∀ ⦃x y⦄, Neon.Poor g x → Neon.Poor g y → x ≠ y →
      ∀ n, Neon.Steps g n x y → 5 ≤ n) →
    (∀ x : {v // ¬Neon.Poor g v}, ∃ y, Triple.Rich (Pack.base g) x y) →
    ((∀ S : Finset V, S.card ≤ 7 → Avoidable (fun a b => a ∈ S ∧ b ∈ S ∧ g a b)) ↔
      ∃ c : V → V → Fin 6, Proper g c ∧ Safe g c) :=
  fun _ _ _ s d a t => Pack.seven s d a t
example : ∀ (V : Type) [Fintype V] (g : V → V → Prop), Simple g → AtMost g 4 →
    Neon.Spaced g 5 → (∀ p, Neon.Poor g p → ∀ x, ¬Neon.Drops g p x) →
    Avoidable g → Free g 6 :=
  fun _ _ _ s d gap st av => Pack.six s d (B1.aligns ⟨s,d,av⟩) gap
    ((Pack.stable_iff (B1.aligns ⟨s,d,av⟩)).mpr st)
#print Quartic.Strip.Window.trace
#print axioms Quartic.Strip.Window.trace
#print Quartic.Strip.Window.extraOpp
#print axioms Quartic.Strip.Window.extraOpp
#print Quartic.Strip.Window.railOpp
#print axioms Quartic.Strip.Window.railOpp
#print Quartic.Strip.Window.itemOpp
#print axioms Quartic.Strip.Window.itemOpp
#print Quartic.Strip.Window.opposite
#print axioms Quartic.Strip.Window.opposite
#print Quartic.rect
#print axioms Quartic.rect
#print Quartic.raw_safe
#print axioms Quartic.raw_safe
#print Quartic.origin
#print axioms Quartic.origin
#print Quartic.spare_support
#print axioms Quartic.spare_support
#print Quartic.Comb.minimum_small
#print axioms Quartic.Comb.minimum_small
#print Quartic.Comb.no_shared
#print axioms Quartic.Comb.no_shared
#print Quartic.Comb.opposite_choices
#print axioms Quartic.Comb.opposite_choices
#print Quartic.Comb.not_best
#print axioms Quartic.Comb.not_best
#print Quartic.Comb.vertical_edge
#print axioms Quartic.Comb.vertical_edge
#print Quartic.Comb.bar_live
#print axioms Quartic.Comb.bar_live
#print Quartic.Comb.bar_colour
#print axioms Quartic.Comb.bar_colour
#print Quartic.Comb.bar_inj
#print axioms Quartic.Comb.bar_inj
#print Quartic.Comb.bar_count
#print axioms Quartic.Comb.bar_count
#print Quartic.Comb.tree_adj
#print axioms Quartic.Comb.tree_adj
#print Quartic.Comb.one_hop
#print axioms Quartic.Comb.one_hop
#print Quartic.Comb.spine
#print axioms Quartic.Comb.spine
#print Quartic.Comb.actual
#print axioms Quartic.Comb.actual
#print Quartic.Comb.included
#print axioms Quartic.Comb.included
#print Quartic.Comb.bars_inj
#print axioms Quartic.Comb.bars_inj
#print Quartic.Comb.contact
#print axioms Quartic.Comb.contact
#print Quartic.degree_floor
#print axioms Quartic.degree_floor
#print Quartic.Four.sg
#print axioms Quartic.Four.sg
#print Quartic.Four.small
#print axioms Quartic.Four.small
#print Quartic.Four.core
#print axioms Quartic.Four.core
#print Quartic.Four.forces
#print axioms Quartic.Four.forces
#print Quartic.Four.degree
#print axioms Quartic.Four.degree
#print Quartic.Four.tf
#print axioms Quartic.Four.tf
#print Quartic.Four.load
#print axioms Quartic.Four.load
#print Quartic.four_iff
#print axioms Quartic.four_iff
#print Quartic.Four.minimal
#print axioms Quartic.Four.minimal
#print Quartic.sharp_load
#print axioms Quartic.sharp_load
#print Quartic.adj
#print axioms Quartic.adj
#print Quartic.rim_mem
#print axioms Quartic.rim_mem
#print Quartic.rim_size
#print axioms Quartic.rim_size
#print Quartic.extra_size
#print axioms Quartic.extra_size
#print Quartic.frontier
#print axioms Quartic.frontier
#print Quartic.Chain.simple
#print axioms Quartic.Chain.simple
#print Quartic.Chain.parity
#print axioms Quartic.Chain.parity
#print Quartic.Chain.tri
#print axioms Quartic.Chain.tri
#print Quartic.Chain.unique
#print axioms Quartic.Chain.unique
#print Quartic.Chain.degree
#print axioms Quartic.Chain.degree
#print Quartic.Chain.apart
#print axioms Quartic.Chain.apart
#print Quartic.Chain.leaf_diag
#print axioms Quartic.Chain.leaf_diag
#print Quartic.Chain.common_core
#print axioms Quartic.Chain.common_core
#print Quartic.Chain.rich_diag
#print axioms Quartic.Chain.rich_diag
#print Quartic.Chain.data_of
#print axioms Quartic.Chain.data_of
#print Quartic.Chain.columns3
#print axioms Quartic.Chain.columns3
#print Quartic.Chain.is_rich
#print axioms Quartic.Chain.is_rich
#print Quartic.Chain.three_only
#print axioms Quartic.Chain.three_only
#print Quartic.Chain.one
#print axioms Quartic.Chain.one
#print Quartic.Chain.unique_side
#print axioms Quartic.Chain.unique_side
#print Quartic.Chain.cover
#print axioms Quartic.Chain.cover
#print Quartic.Chain.fifteen_chain
#print axioms Quartic.Chain.fifteen_chain
#print Quartic.Chain.ink_sym
#print axioms Quartic.Chain.ink_sym
#print Quartic.Chain.proper
#print axioms Quartic.Chain.proper
#print Quartic.Chain.handles
#print axioms Quartic.Chain.handles
#print Quartic.Chain.basic
#print axioms Quartic.Chain.basic
#print Quartic.Chain.safe
#print axioms Quartic.Chain.safe
#print Quartic.Chain.coded
#print axioms Quartic.Chain.coded
#print Quartic.Chain.lay
#print axioms Quartic.Chain.lay
#print Quartic.Chain.bar_eq
#print axioms Quartic.Chain.bar_eq
#print Quartic.Chain.rung
#print axioms Quartic.Chain.rung
#print Quartic.Chain.ink0
#print axioms Quartic.Chain.ink0
#print Quartic.Chain.consecutive
#print axioms Quartic.Chain.consecutive
#print Quartic.Chain.through
#print axioms Quartic.Chain.through
#print Quartic.Over.sym
#print axioms Quartic.Over.sym
#print Quartic.Sparse.fork
#print axioms Quartic.Sparse.fork
#print Quartic.Sparse.join
#print axioms Quartic.Sparse.join
#print Quartic.Together.sym
#print axioms Quartic.Together.sym
#print Quartic.Together.trans
#print axioms Quartic.Together.trans
#print Quartic.inside
#print axioms Quartic.inside
#print Quartic.self
#print axioms Quartic.self
#print Quartic.same
#print axioms Quartic.same
#print Quartic.Step.join
#print axioms Quartic.Step.join
#print Quartic.centre
#print axioms Quartic.centre
#print Quartic.neg_forces
#print axioms Quartic.neg_forces
#print Quartic.Free.possible
#print axioms Quartic.Free.possible
#print Quartic.columns
#print axioms Quartic.columns
#print Quartic.classification
#print axioms Quartic.classification
#print Quartic.small_iff
#print axioms Quartic.small_iff
#print Quartic.enlarge
#print axioms Quartic.enlarge
#print Quartic.necessary
#print axioms Quartic.necessary
#print Quartic.Comb.all_mem
#print axioms Quartic.Comb.all_mem
#print Quartic.Comb.count_all
#print axioms Quartic.Comb.count_all
#print Quartic.Comb.actual_clique
#print axioms Quartic.Comb.actual_clique
#print Quartic.Comb.too_many
#print axioms Quartic.Comb.too_many
#print Quartic.Comb.old_obstruction
#print axioms Quartic.Comb.old_obstruction
#print Quartic.Comb.distinction
#print axioms Quartic.Comb.distinction
#print Quartic.Strip.along
#print axioms Quartic.Strip.along
#print Quartic.Strip.close
#print axioms Quartic.Strip.close
#print Quartic.Strip.crowded
#print axioms Quartic.Strip.crowded
#print Quartic.clustered_palette
#print axioms Quartic.clustered_palette
#print Quartic.deg_sub
#print axioms Quartic.deg_sub
#print Quartic.deg_small
#print axioms Quartic.deg_small
#print Quartic.vol_sub
#print axioms Quartic.vol_sub
#print Quartic.seed_in
#print axioms Quartic.seed_in
#print Quartic.next_in
#print axioms Quartic.next_in
#print Quartic.hood_size
#print axioms Quartic.hood_size
#print Quartic.cross_mem
#print axioms Quartic.cross_mem
#print Quartic.one_inside
#print axioms Quartic.one_inside
#print Quartic.residual_cut
#print axioms Quartic.residual_cut
#print Quartic.cover_hood
#print axioms Quartic.cover_hood
#print Quartic.one
#print axioms Quartic.one
#print Quartic.first
#print axioms Quartic.first
#print Quartic.last
#print axioms Quartic.last
#print Quartic.alt
#print axioms Quartic.alt
#print Quartic.rail
#print axioms Quartic.rail
#print Quartic.independent
#print axioms Quartic.independent
#print Quartic.from_edge
#print axioms Quartic.from_edge
#print Quartic.match_class
#print axioms Quartic.match_class
#print Quartic.Comb.base_s
#print axioms Quartic.Comb.base_s
#print Quartic.Comb.adj_s
#print axioms Quartic.Comb.adj_s
#print Quartic.Comb.no_square
#print axioms Quartic.Comb.no_square
#print Quartic.Comb.shape
#print axioms Quartic.Comb.shape
#print Quartic.Comb.pair_uniq
#print axioms Quartic.Comb.pair_uniq
#print Quartic.Comb.overlap
#print axioms Quartic.Comb.overlap
#print Quartic.Comb.inject
#print axioms Quartic.Comb.inject
#print Quartic.Comb.simple
#print axioms Quartic.Comb.simple
#print Quartic.Comb.edge
#print axioms Quartic.Comb.edge
#print Quartic.Comb.nonpin
#print axioms Quartic.Comb.nonpin
#print Quartic.Comb.single
#print axioms Quartic.Comb.single
#print Quartic.Comb.owner
#print axioms Quartic.Comb.owner
#print Quartic.separated_palette
#print axioms Quartic.separated_palette
#print Quartic.trim
#print axioms Quartic.trim
#print Quartic.Tight.some
#print axioms Quartic.Tight.some
#print Quartic.Tight.pressure
#print axioms Quartic.Tight.pressure
#print Quartic.Tight.closed
#print axioms Quartic.Tight.closed
#print Quartic.Tight.many
#print axioms Quartic.Tight.many
#print Quartic.bag_meet
#print axioms Quartic.bag_meet
#print Quartic.Exchange.bounded_close
#print axioms Quartic.Exchange.bounded_close
#print Quartic.Exchange.Parallel.clean
#print axioms Quartic.Exchange.Parallel.clean
#print Quartic.Exchange.Best.refines
#print axioms Quartic.Exchange.Best.refines
#print Quartic.Exchange.charged_rim
#print axioms Quartic.Exchange.charged_rim
#print Quartic.Exchange.changed
#print axioms Quartic.Exchange.changed
#print Quartic.Exchange.all_cost
#print axioms Quartic.Exchange.all_cost
#print Quartic.Exchange.few
#print axioms Quartic.Exchange.few
#print Quartic.Exchange.transverse
#print axioms Quartic.Exchange.transverse
#print Quartic.Exchange.parallel_cut
#print axioms Quartic.Exchange.parallel_cut
#print Quartic.hit_bound
#print axioms Quartic.hit_bound
#print Quartic.petals
#print axioms Quartic.petals
#print Quartic.extract
#print axioms Quartic.extract
#print Quartic.residual
#print axioms Quartic.residual
#print Quartic.Exchange.StrongTip.old
#print axioms Quartic.Exchange.StrongTip.old
#print Quartic.Exchange.budget_right
#print axioms Quartic.Exchange.budget_right
#print Quartic.Exchange.second
#print axioms Quartic.Exchange.second
#print Quartic.Exchange.guarded
#print axioms Quartic.Exchange.guarded
#print Quartic.Exchange.strengthened
#print axioms Quartic.Exchange.strengthened
#print Quartic.Frame.down
#print axioms Quartic.Frame.down
#print Quartic.cut_simple
#print axioms Quartic.cut_simple
#print Quartic.away_edges
#print axioms Quartic.away_edges
#print Quartic.put_back
#print axioms Quartic.put_back
#print Quartic.core_palette
#print axioms Quartic.core_palette
#print Quartic.SparseOn.mono
#print axioms Quartic.SparseOn.mono
#print Quartic.first_neighbour
#print axioms Quartic.first_neighbour
#print Quartic.two_neighbours
#print axioms Quartic.two_neighbours
#print Quartic.volume_insert
#print axioms Quartic.volume_insert
#print Quartic.peak_exists
#print axioms Quartic.peak_exists
#print Quartic.Peak.unique
#print axioms Quartic.Peak.unique
#print Quartic.Peak.thin
#print axioms Quartic.Peak.thin
#print Quartic.Peak.lower
#print axioms Quartic.Peak.lower
#print Quartic.Comb.mark_sym
#print axioms Quartic.Comb.mark_sym
#print Quartic.Comb.zero_mark
#print axioms Quartic.Comb.zero_mark
#print Quartic.Comb.mark_inj
#print axioms Quartic.Comb.mark_inj
#print Quartic.Comb.unique
#print axioms Quartic.Comb.unique
#print Quartic.Comb.read_pair
#print axioms Quartic.Comb.read_pair
#print Quartic.Comb.proper
#print axioms Quartic.Comb.proper
#print Quartic.Comb.colours
#print axioms Quartic.Comb.colours
#print Quartic.Comb.safe
#print axioms Quartic.Comb.safe
#print Quartic.Comb.possible
#print axioms Quartic.Comb.possible
#print Quartic.Comb.coded
#print axioms Quartic.Comb.coded
#print Quartic.Comb.both
#print axioms Quartic.Comb.both
#print Quartic.Exchange.other_side
#print axioms Quartic.Exchange.other_side
#print Quartic.Exchange.sift_layout
#print axioms Quartic.Exchange.sift_layout
#print Quartic.Exchange.sift_only
#print axioms Quartic.Exchange.sift_only
#print Quartic.Exchange.sift_real
#print axioms Quartic.Exchange.sift_real
#print Quartic.Exchange.exact_minimal
#print axioms Quartic.Exchange.exact_minimal
#print Quartic.Exchange.sift_minimal
#print axioms Quartic.Exchange.sift_minimal
#print Quartic.sum_deg_swap
#print axioms Quartic.sum_deg_swap
#print Quartic.double_cross
#print axioms Quartic.double_cross
#print Quartic.expand_step
#print axioms Quartic.expand_step
#print Quartic.expand_all
#print axioms Quartic.expand_all
#print Quartic.hood_mono
#print axioms Quartic.hood_mono
#print Quartic.expansion
#print axioms Quartic.expansion
#print Quartic.minimum_three
#print axioms Quartic.minimum_three
#print Quartic.cell_mem
#print axioms Quartic.cell_mem
#print Quartic.live_pair
#print axioms Quartic.live_pair
#print Quartic.proper_sets
#print axioms Quartic.proper_sets
#print Quartic.encode
#print axioms Quartic.encode
#print Quartic.ed
#print axioms Quartic.ed
#print Quartic.extend
#print axioms Quartic.extend
#print Quartic.restrict
#print axioms Quartic.restrict
#print Quartic.peel_iff
#print axioms Quartic.peel_iff
#print Quartic.in_every_colouring
#print axioms Quartic.in_every_colouring
#print Quartic.encoded_family
#print axioms Quartic.encoded_family
#print Quartic.family_exists
#print axioms Quartic.family_exists
#print Quartic.Family.tips
#print axioms Quartic.Family.tips
#print Quartic.Family.degree
#print axioms Quartic.Family.degree
#print Quartic.Only.read
#print axioms Quartic.Only.read
#print Quartic.no_private
#print axioms Quartic.no_private
#print Quartic.full_neighbours
#print axioms Quartic.full_neighbours
#print Quartic.Peak.leg
#print axioms Quartic.Peak.leg
#print Quartic.Peak.stays
#print axioms Quartic.Peak.stays
#print Quartic.assign
#print axioms Quartic.assign
#print Quartic.paint
#print axioms Quartic.paint
#print Quartic.Growth.cap_step
#print axioms Quartic.Growth.cap_step
#print Quartic.Growth.to_mem
#print axioms Quartic.Growth.to_mem
#print Quartic.Growth.ball_zero
#print axioms Quartic.Growth.ball_zero
#print Quartic.Growth.ball_step
#print axioms Quartic.Growth.ball_step
#print Quartic.Growth.inside
#print axioms Quartic.Growth.inside
#print Quartic.Growth.advance
#print axioms Quartic.Growth.advance
#print Quartic.Growth.parent
#print axioms Quartic.Growth.parent
#print Quartic.Growth.prev
#print axioms Quartic.Growth.prev
#print Quartic.Growth.shell_bound
#print axioms Quartic.Growth.shell_bound
#print Quartic.Growth.ball_bound
#print axioms Quartic.Growth.ball_bound
#print Quartic.Growth.Reach.step
#print axioms Quartic.Growth.Reach.step
#print Quartic.Growth.equiv
#print axioms Quartic.Growth.equiv
#print Quartic.Growth.stopped
#print axioms Quartic.Growth.stopped
#print Quartic.HallMarriageTheorem.hall_cond_of_erase
#print axioms Quartic.HallMarriageTheorem.hall_cond_of_erase
#print Quartic.HallMarriageTheorem.hall_hard_inductive_step_A
#print axioms Quartic.HallMarriageTheorem.hall_hard_inductive_step_A
#print Quartic.HallMarriageTheorem.hall_cond_of_restrict
#print axioms Quartic.HallMarriageTheorem.hall_cond_of_restrict
#print Quartic.HallMarriageTheorem.hall_cond_of_compl
#print axioms Quartic.HallMarriageTheorem.hall_cond_of_compl
#print Quartic.HallMarriageTheorem.hall_hard_inductive_step_B
#print axioms Quartic.HallMarriageTheorem.hall_hard_inductive_step_B
#print Quartic.HallMarriageTheorem.hall_hard_inductive
#print axioms Quartic.HallMarriageTheorem.hall_hard_inductive
#print Quartic.finite_hall
#print axioms Quartic.finite_hall
#print Quartic.Strip.degThree
#print axioms Quartic.Strip.degThree
#print Quartic.Strip.one_rail
#print axioms Quartic.Strip.one_rail
#print Quartic.Strip.boost
#print axioms Quartic.Strip.boost
#print Quartic.Comb.interval_at
#print axioms Quartic.Comb.interval_at
#print Quartic.Comb.Interval.eq_point
#print axioms Quartic.Comb.Interval.eq_point
#print Quartic.Comb.Interval.cross
#print axioms Quartic.Comb.Interval.cross
#print Quartic.Comb.Interval.spoke
#print axioms Quartic.Comb.Interval.spoke
#print Quartic.Comb.Interval.rail
#print axioms Quartic.Comb.Interval.rail
#print Quartic.Comb.Interval.chord
#print axioms Quartic.Comb.Interval.chord
#print Quartic.Comb.Interval.member
#print axioms Quartic.Comb.Interval.member
#print Quartic.Comb.Interval.inside
#print axioms Quartic.Comb.Interval.inside
#print Quartic.Comb.Interval.separate
#print axioms Quartic.Comb.Interval.separate
#print Quartic.Comb.Interval.cells
#print axioms Quartic.Comb.Interval.cells
#print Quartic.Comb.Interval.count
#print axioms Quartic.Comb.Interval.count
#print Quartic.Joint.exact_iff
#print axioms Quartic.Joint.exact_iff
#print Quartic.Joint.pivot
#print axioms Quartic.Joint.pivot
#print Quartic.Joint.least
#print axioms Quartic.Joint.least
#print Quartic.Joint.necessary
#print axioms Quartic.Joint.necessary
#print Quartic.Joint.sym
#print axioms Quartic.Joint.sym
#print Quartic.Joint.realizes
#print axioms Quartic.Joint.realizes
#print Quartic.Joint.feasible
#print axioms Quartic.Joint.feasible
#print Quartic.Joint.common
#print axioms Quartic.Joint.common
#print Quartic.Joint.recover
#print axioms Quartic.Joint.recover
#print Quartic.Joint.loss
#print axioms Quartic.Joint.loss
#print Quartic.Joint.best_iff
#print axioms Quartic.Joint.best_iff
#print Quartic.tag_swap
#print axioms Quartic.tag_swap
#print Quartic.spare_swap
#print axioms Quartic.spare_swap
#print Quartic.pairs
#print axioms Quartic.pairs
#print Quartic.cancel_pair
#print axioms Quartic.cancel_pair
#print Quartic.extra_tag
#print axioms Quartic.extra_tag
#print Quartic.raw_sym
#print axioms Quartic.raw_sym
#print Quartic.ordinary
#print axioms Quartic.ordinary
#print Quartic.base_tag
#print axioms Quartic.base_tag
#print Quartic.tag_current
#print axioms Quartic.tag_current
#print Quartic.tag_private
#print axioms Quartic.tag_private
#print Quartic.raw_proper
#print axioms Quartic.raw_proper
#print Quartic.Comb.next_label
#print axioms Quartic.Comb.next_label
#print Quartic.Comb.rung_label
#print axioms Quartic.Comb.rung_label
#print Quartic.Comb.opposite_read
#print axioms Quartic.Comb.opposite_read
#print Quartic.Comb.blocked
#print axioms Quartic.Comb.blocked
#print Quartic.Comb.no_tip
#print axioms Quartic.Comb.no_tip
#print Quartic.Comb.compressed
#print axioms Quartic.Comb.compressed
#print Quartic.Layer.live
#print axioms Quartic.Layer.live
#print Quartic.Layer.fresh
#print axioms Quartic.Layer.fresh
#print Quartic.Layer.step
#print axioms Quartic.Layer.step
#print Quartic.layer_cost
#print axioms Quartic.layer_cost
#print Quartic.thin_layer
#print axioms Quartic.thin_layer
#print Quartic.layer_extension
#print axioms Quartic.layer_extension
#print Quartic.Strip.end_small
#print axioms Quartic.Strip.end_small
#print Quartic.Strip.end_subset
#print axioms Quartic.Strip.end_subset
#print Quartic.Strip.end_low
#print axioms Quartic.Strip.end_low
#print Quartic.Strip.plain_total
#print axioms Quartic.Strip.plain_total
#print Quartic.Strip.local_mass
#print axioms Quartic.Strip.local_mass
#print Quartic.Triple.stolen
#print axioms Quartic.Triple.stolen
#print Quartic.Triple.third
#print axioms Quartic.Triple.third
#print Quartic.Triple.star
#print axioms Quartic.Triple.star
#print Quartic.Triple.cross
#print axioms Quartic.Triple.cross
#print Quartic.Triple.propagate
#print axioms Quartic.Triple.propagate
#print Quartic.Triple.lock_row
#print axioms Quartic.Triple.lock_row
#print Quartic.Triple.locked
#print axioms Quartic.Triple.locked
#print Quartic.Triple.stable
#print axioms Quartic.Triple.stable
#print Quartic.first_line
#print axioms Quartic.first_line
#print Quartic.lengthen
#print axioms Quartic.lengthen
#print Quartic.shell_line
#print axioms Quartic.shell_line
#print Quartic.Comb.Interval.position
#print axioms Quartic.Comb.Interval.position
#print Quartic.Comb.Interval.move
#print axioms Quartic.Comb.Interval.move
#print Quartic.Comb.Interval.in_slab
#print axioms Quartic.Comb.Interval.in_slab
#print Quartic.Comb.Interval.coordinate
#print axioms Quartic.Comb.Interval.coordinate
#print Quartic.Comb.Interval.near
#print axioms Quartic.Comb.Interval.near
#print Quartic.Comb.Interval.frequent
#print axioms Quartic.Comb.Interval.frequent
#print Quartic.Comb.Interval.witness
#print axioms Quartic.Comb.Interval.witness
#print Quartic.Comb.ends
#print axioms Quartic.Comb.ends
#print Quartic.necessary_for_negative
#print axioms Quartic.necessary_for_negative
#print Quartic.finite_bounds
#print axioms Quartic.finite_bounds
#print Quartic.Strip.row_disjoint
#print axioms Quartic.Strip.row_disjoint
#print Quartic.Strip.row_inj
#print axioms Quartic.Strip.row_inj
#print Quartic.Strip.count_points
#print axioms Quartic.Strip.count_points
#print Quartic.Strip.contains_points
#print axioms Quartic.Strip.contains_points
#print Quartic.Strip.sum_points
#print axioms Quartic.Strip.sum_points
#print Quartic.Strip.rim_lower
#print axioms Quartic.Strip.rim_lower
#print Quartic.Strip.middle
#print axioms Quartic.Strip.middle
#print Quartic.Strip.block_gain
#print axioms Quartic.Strip.block_gain
#print Quartic.Strip.blocks
#print axioms Quartic.Strip.blocks
#print Quartic.Exchange.track_layout
#print axioms Quartic.Exchange.track_layout
#print Quartic.Exchange.layout_exists
#print axioms Quartic.Exchange.layout_exists
#print Quartic.Exchange.recorded
#print axioms Quartic.Exchange.recorded
#print Quartic.Exchange.best_exists
#print axioms Quartic.Exchange.best_exists
#print Quartic.Exchange.related
#print axioms Quartic.Exchange.related
#print Quartic.Exchange.Layout.distinct
#print axioms Quartic.Exchange.Layout.distinct
#print Quartic.Exchange.Layout.safe
#print axioms Quartic.Exchange.Layout.safe
#print Quartic.Exchange.Layout.live
#print axioms Quartic.Exchange.Layout.live
#print Quartic.Exchange.Best.real
#print axioms Quartic.Exchange.Best.real
#print Quartic.Exchange.Best.actual
#print axioms Quartic.Exchange.Best.actual
#print Quartic.Exchange.Best.balance
#print axioms Quartic.Exchange.Best.balance
#print Quartic.Neon.copyEntry
#print axioms Quartic.Neon.copyEntry
#print Quartic.Neon.palette
#print axioms Quartic.Neon.palette
#print Quartic.Neon.reserve
#print axioms Quartic.Neon.reserve
#print Quartic.Neon.apart
#print axioms Quartic.Neon.apart
#print Quartic.Neon.noTriangle
#print axioms Quartic.Neon.noTriangle
#print Quartic.Neon.plan
#print axioms Quartic.Neon.plan
#print Quartic.Neon.single
#print axioms Quartic.Neon.single
#print Quartic.Neon.singleFive
#print axioms Quartic.Neon.singleFive
#print Quartic.Neon.singleSix
#print axioms Quartic.Neon.singleSix
#print Quartic.Neon.Core.edges
#print axioms Quartic.Neon.Core.edges
#print Quartic.Neon.Core.simple
#print axioms Quartic.Neon.Core.simple
#print Quartic.Neon.Core.profile
#print axioms Quartic.Neon.Core.profile
#print Quartic.Neon.Core.degree
#print axioms Quartic.Neon.Core.degree
#print Quartic.Neon.Core.proper
#print axioms Quartic.Neon.Core.proper
#print Quartic.Neon.Core.allSquares
#print axioms Quartic.Neon.Core.allSquares
#print Quartic.Neon.Core.safe
#print axioms Quartic.Neon.Core.safe
#print Quartic.Neon.Core.six
#print axioms Quartic.Neon.Core.six
#print Quartic.Neon.Core.grid0
#print axioms Quartic.Neon.Core.grid0
#print Quartic.Neon.Core.grid1
#print axioms Quartic.Neon.Core.grid1
#print Quartic.Neon.Core.noFive
#print axioms Quartic.Neon.Core.noFive
#print Quartic.Neon.byCount
#print axioms Quartic.Neon.byCount
#print Quartic.Neon.threshold
#print axioms Quartic.Neon.threshold
#print Quartic.Neon.Core.mates
#print axioms Quartic.Neon.Core.mates
#print Quartic.Neon.Core.poor
#print axioms Quartic.Neon.Core.poor
#print Quartic.Neon.Core.commonOne
#print axioms Quartic.Neon.Core.commonOne
#print Quartic.Neon.Core.spaced
#print axioms Quartic.Neon.Core.spaced
#print Quartic.Neon.Core.result
#print axioms Quartic.Neon.Core.result
#print Quartic.Neon.Triangle.mates
#print axioms Quartic.Neon.Triangle.mates
#print Quartic.Neon.Triangle.poor
#print axioms Quartic.Neon.Triangle.poor
#print Quartic.Neon.Triangle.separated
#print axioms Quartic.Neon.Triangle.separated
#print Quartic.Neon.Triangle.close
#print axioms Quartic.Neon.Triangle.close
#print Quartic.Neon.Triangle.result
#print axioms Quartic.Neon.Triangle.result
#print Quartic.Neon.avail
#print axioms Quartic.Neon.avail
#print Quartic.Neon.extend_iff
#print axioms Quartic.Neon.extend_iff
#print Quartic.Neon.capAfter
#print axioms Quartic.Neon.capAfter
#print Quartic.Neon.countAvail
#print axioms Quartic.Neon.countAvail
#print Quartic.Neon.listSize
#print axioms Quartic.Neon.listSize
#print Quartic.Neon.extendCap
#print axioms Quartic.Neon.extendCap
#print Quartic.Neon.noLoss
#print axioms Quartic.Neon.noLoss
#print Quartic.Neon.deletedFive
#print axioms Quartic.Neon.deletedFive
#print Quartic.Neon.singletonBound
#print axioms Quartic.Neon.singletonBound
#print Quartic.Neon.concat
#print axioms Quartic.Neon.concat
#print Quartic.Neon.backwards
#print axioms Quartic.Neon.backwards
#print Quartic.Neon.connectedBy
#print axioms Quartic.Neon.connectedBy
#print Quartic.Neon.liftSteps
#print axioms Quartic.Neon.liftSteps
#print Quartic.Neon.height
#print axioms Quartic.Neon.height
#print Quartic.Neon.roomByCount
#print axioms Quartic.Neon.roomByCount
#print Quartic.Neon.Piece.simpleJoin
#print axioms Quartic.Neon.Piece.simpleJoin
#print Quartic.Neon.Piece.connectJoin
#print axioms Quartic.Neon.Piece.connectJoin
#print Quartic.Neon.Piece.degreeJoin
#print axioms Quartic.Neon.Piece.degreeJoin
#print Quartic.Neon.Piece.roomJoin
#print axioms Quartic.Neon.Piece.roomJoin
#print Quartic.Neon.Piece.properJoin
#print axioms Quartic.Neon.Piece.properJoin
#print Quartic.Neon.Piece.safeJoin
#print axioms Quartic.Neon.Piece.safeJoin
#print Quartic.Neon.twoOnly
#print axioms Quartic.Neon.twoOnly
#print Quartic.Neon.twinEdge
#print axioms Quartic.Neon.twinEdge
#print Quartic.Neon.outgoing
#print axioms Quartic.Neon.outgoing
#print Quartic.Neon.tipClear
#print axioms Quartic.Neon.tipClear
#print Quartic.Neon.twinSpare
#print axioms Quartic.Neon.twinSpare
#print Quartic.Neon.switch_pair
#print axioms Quartic.Neon.switch_pair
#print Quartic.Neon.three
#print axioms Quartic.Neon.three
#print Quartic.Neon.dropTest
#print axioms Quartic.Neon.dropTest
#print Quartic.Neon.forget
#print axioms Quartic.Neon.forget
#print Quartic.Neon.loss_iff
#print axioms Quartic.Neon.loss_iff
#print Quartic.Neon.uniqueMate
#print axioms Quartic.Neon.uniqueMate
#print Quartic.Neon.partner
#print axioms Quartic.Neon.partner
#print Quartic.Neon.trichotomy
#print axioms Quartic.Neon.trichotomy
#print Quartic.Neon.forced
#print axioms Quartic.Neon.forced
#print Quartic.Neon.seeded
#print axioms Quartic.Neon.seeded
#print Quartic.Neon.splitSwatch
#print axioms Quartic.Neon.splitSwatch
#print Quartic.Neon.high_ne
#print axioms Quartic.Neon.high_ne
#print Quartic.Neon.atCap
#print axioms Quartic.Neon.atCap
#print Quartic.Neon.covers
#print axioms Quartic.Neon.covers
#print Quartic.Neon.touches
#print axioms Quartic.Neon.touches
#print Quartic.Neon.distinguish
#print axioms Quartic.Neon.distinguish
#print Quartic.Neon.oneInternal
#print axioms Quartic.Neon.oneInternal
#print Quartic.Neon.changeSym
#print axioms Quartic.Neon.changeSym
#print Quartic.Neon.changeProper
#print axioms Quartic.Neon.changeProper
#print Quartic.Neon.changeSafe
#print axioms Quartic.Neon.changeSafe
#print Quartic.Neon.Triangle.edges
#print axioms Quartic.Neon.Triangle.edges
#print Quartic.Neon.Triangle.simple
#print axioms Quartic.Neon.Triangle.simple
#print Quartic.Neon.Triangle.profile
#print axioms Quartic.Neon.Triangle.profile
#print Quartic.Neon.Triangle.degree
#print axioms Quartic.Neon.Triangle.degree
#print Quartic.Neon.Triangle.proper
#print axioms Quartic.Neon.Triangle.proper
#print Quartic.Neon.Triangle.allSquares
#print axioms Quartic.Neon.Triangle.allSquares
#print Quartic.Neon.Triangle.safe
#print axioms Quartic.Neon.Triangle.safe
#print Quartic.Neon.Triangle.six
#print axioms Quartic.Neon.Triangle.six
#print Quartic.Neon.Triangle.grid0
#print axioms Quartic.Neon.Triangle.grid0
#print Quartic.Neon.Triangle.grid1
#print axioms Quartic.Neon.Triangle.grid1
#print Quartic.Neon.Triangle.grid2
#print axioms Quartic.Neon.Triangle.grid2
#print Quartic.Neon.Triangle.noFive
#print axioms Quartic.Neon.Triangle.noFive
#print Quartic.Frequent.mono
#print axioms Quartic.Frequent.mono
#print Quartic.critical_frequent
#print axioms Quartic.critical_frequent
#print Quartic.palette_large
#print axioms Quartic.palette_large
#print Quartic.simultaneous
#print axioms Quartic.simultaneous
#print Quartic.by_strips
#print axioms Quartic.by_strips
#print Quartic.rational_palette
#print axioms Quartic.rational_palette
#print Quartic.overlap
#print axioms Quartic.overlap
#print Quartic.Seven.simple
#print axioms Quartic.Seven.simple
#print Quartic.Seven.degree
#print axioms Quartic.Seven.degree
#print Quartic.Seven.no_four
#print axioms Quartic.Seven.no_four
#print Quartic.Seven.forces
#print axioms Quartic.Seven.forces
#print Quartic.Seven.boundary
#print axioms Quartic.Seven.boundary
#print Quartic.card_two_of_triples
#print axioms Quartic.card_two_of_triples
#print Quartic.owners
#print axioms Quartic.owners
#print Quartic.Pack.contracts
#print axioms Quartic.Pack.contracts
#print Quartic.Pack.countPairs
#print axioms Quartic.Pack.countPairs
#print Quartic.Pack.area
#print axioms Quartic.Pack.area
#print Quartic.Pack.Board.midSym
#print axioms Quartic.Pack.Board.midSym
#print Quartic.Pack.Board.sym
#print axioms Quartic.Pack.Board.sym
#print Quartic.Pack.Board.spare
#print axioms Quartic.Pack.Board.spare
#print Quartic.Pack.Board.proper
#print axioms Quartic.Pack.Board.proper
#print Quartic.Pack.Board.tip
#print axioms Quartic.Pack.Board.tip
#print Quartic.Pack.Board.pairZero
#print axioms Quartic.Pack.Board.pairZero
#print Quartic.Pack.Board.double
#print axioms Quartic.Pack.Board.double
#print Quartic.Pack.Board.via
#print axioms Quartic.Pack.Board.via
#print Quartic.Pack.Board.diag
#print axioms Quartic.Pack.Board.diag
#print Quartic.Pack.Board.safe
#print axioms Quartic.Pack.Board.safe
#print Quartic.Pack.Board.around
#print axioms Quartic.Pack.Board.around
#print Quartic.Pack.Board.contact
#print axioms Quartic.Pack.Board.contact
#print Quartic.Pack.Board.clear
#print axioms Quartic.Pack.Board.clear
#print Quartic.Corridor.joinBound
#print axioms Quartic.Corridor.joinBound
#print Quartic.Corridor.reserve
#print axioms Quartic.Corridor.reserve
#print Quartic.Corridor.outside
#print axioms Quartic.Corridor.outside
#print Quartic.Corridor.middle
#print axioms Quartic.Corridor.middle
#print Quartic.Corridor.anyRun
#print axioms Quartic.Corridor.anyRun
#print Quartic.Corridor.fill
#print axioms Quartic.Corridor.fill
#print Quartic.Corridor.bridge
#print axioms Quartic.Corridor.bridge
#print Quartic.Pack.double
#print axioms Quartic.Pack.double
#print Quartic.Pack.Eight.simple
#print axioms Quartic.Pack.Eight.simple
#print Quartic.Pack.Eight.degree
#print axioms Quartic.Pack.Eight.degree
#print Quartic.Pack.Eight.rich
#print axioms Quartic.Pack.Eight.rich
#print Quartic.Pack.Eight.spaced
#print axioms Quartic.Pack.Eight.spaced
#print Quartic.Pack.Eight.stable
#print axioms Quartic.Pack.Eight.stable
#print Quartic.Pack.Eight.no
#print axioms Quartic.Pack.Eight.no
#print Quartic.Pack.Eight.check
#print axioms Quartic.Pack.Eight.check
#print Quartic.Pack.Eight.sixLocal
#print axioms Quartic.Pack.Eight.sixLocal
#print Quartic.Exchange.Layout.compress
#print axioms Quartic.Exchange.Layout.compress
#print Quartic.Exchange.Packets.realize
#print axioms Quartic.Exchange.Packets.realize
#print Quartic.Exchange.Packets.solve
#print axioms Quartic.Exchange.Packets.solve
#print Quartic.Exchange.Packets.palette
#print axioms Quartic.Exchange.Packets.palette
#print Quartic.Pack.alone
#print axioms Quartic.Pack.alone
#print Quartic.Pack.common
#print axioms Quartic.Pack.common
#print Quartic.Pack.glue
#print axioms Quartic.Pack.glue
#print Quartic.Pack.jointly
#print axioms Quartic.Pack.jointly
#print Quartic.Pack.touched
#print axioms Quartic.Pack.touched
#print Quartic.Pack.twoMany
#print axioms Quartic.Pack.twoMany
#print Quartic.Pack.fullClosed
#print axioms Quartic.Pack.fullClosed
#print Quartic.Pack.keyLists
#print axioms Quartic.Pack.keyLists
#print Quartic.Pack.stable_iff
#print axioms Quartic.Pack.stable_iff
#print Quartic.Pack.six
#print axioms Quartic.Pack.six
#print Quartic.Pack.classify
#print axioms Quartic.Pack.classify
#print Quartic.Pack.alignedSeven
#print axioms Quartic.Pack.alignedSeven
#print Quartic.Pack.seven
#print axioms Quartic.Pack.seven
#print Quartic.Pack.coreStable
#print axioms Quartic.Pack.coreStable
#print Quartic.Pack.bestColour
#print axioms Quartic.Pack.bestColour
#print Quartic.Pack.bestLocal
#print axioms Quartic.Pack.bestLocal
#print Quartic.Pack.remote
#print axioms Quartic.Pack.remote
#print Quartic.Pack.slots
#print axioms Quartic.Pack.slots
#print Quartic.Pack.Ready.congr
#print axioms Quartic.Pack.Ready.congr
#print Quartic.Pack.regular
#print axioms Quartic.Pack.regular
#print Quartic.Comb.fixed
#print axioms Quartic.Comb.fixed
#print Quartic.Comb.same_page
#print axioms Quartic.Comb.same_page
#print Quartic.Comb.local_square
#print axioms Quartic.Comb.local_square
#print Quartic.Comb.diff
#print axioms Quartic.Comb.diff
#print Quartic.Comb.other_eq
#print axioms Quartic.Comb.other_eq
#print Quartic.Comb.local_deg
#print axioms Quartic.Comb.local_deg
#print Quartic.Comb.bound
#print axioms Quartic.Comb.bound
#print Quartic.track_size
#print axioms Quartic.track_size
#print Quartic.without_strip
#print axioms Quartic.without_strip
#print Quartic.Narrow.mono
#print axioms Quartic.Narrow.mono
#print Quartic.general_width
#print axioms Quartic.general_width
#print Quartic.critical_long
#print axioms Quartic.critical_long
#print Quartic.separated_palette_four
#print axioms Quartic.separated_palette_four
#print Quartic.B1.Blocks.richEq
#print axioms Quartic.B1.Blocks.richEq
#print Quartic.B1.Blocks.Bare.rot
#print axioms Quartic.B1.Blocks.Bare.rot
#print Quartic.B1.Blocks.Bare.rev
#print axioms Quartic.B1.Blocks.Bare.rev
#print Quartic.B1.Blocks.Bare.lone
#print axioms Quartic.B1.Blocks.Bare.lone
#print Quartic.B1.Blocks.Bare.twice
#print axioms Quartic.B1.Blocks.Bare.twice
#print Quartic.B1.Blocks.Bare.needGap
#print axioms Quartic.B1.Blocks.Bare.needGap
#print Quartic.B1.Blocks.far_pair
#print axioms Quartic.B1.Blocks.far_pair
#print Quartic.B1.Blocks.joinedEnds
#print axioms Quartic.B1.Blocks.joinedEnds
#print Quartic.B1.Blocks.Scheme.viaGap
#print axioms Quartic.B1.Blocks.Scheme.viaGap
#print Quartic.B1.Blocks.Scheme.diagonal
#print axioms Quartic.B1.Blocks.Scheme.diagonal
#print Quartic.B1.Blocks.Scheme.safe
#print axioms Quartic.B1.Blocks.Scheme.safe
#print Quartic.B1.local_five
#print axioms Quartic.B1.local_five
#print Quartic.B1.five
#print axioms Quartic.B1.five
#print Quartic.B1.classify
#print axioms Quartic.B1.classify
#print Quartic.B1.Blocks.sameU
#print axioms Quartic.B1.Blocks.sameU
#print Quartic.B1.Blocks.oppU
#print axioms Quartic.B1.Blocks.oppU
#print Quartic.B1.Blocks.inU
#print axioms Quartic.B1.Blocks.inU
#print Quartic.B1.Blocks.different
#print axioms Quartic.B1.Blocks.different
#print Quartic.B1.Blocks.local_edge
#print axioms Quartic.B1.Blocks.local_edge
#print Quartic.B1.Blocks.simple
#print axioms Quartic.B1.Blocks.simple
#print Quartic.B1.Blocks.degree
#print axioms Quartic.B1.Blocks.degree
#print Quartic.B1.Blocks.palette
#print axioms Quartic.B1.Blocks.palette
#print Quartic.B1.chooseThree
#print axioms Quartic.B1.chooseThree
#print Quartic.B1.swatch_exists
#print axioms Quartic.B1.swatch_exists
#print Quartic.B1.aligns
#print axioms Quartic.B1.aligns
#print Quartic.B1.rows
#print axioms Quartic.B1.rows
#print Quartic.B1.Rows.spare
#print axioms Quartic.B1.Rows.spare
#print Quartic.B1.Rows.other
#print axioms Quartic.B1.Rows.other
#print Quartic.B1.Rows.reverseCol
#print axioms Quartic.B1.Rows.reverseCol
#print Quartic.B1.Rows.duplicate
#print axioms Quartic.B1.Rows.duplicate
#print Quartic.B1.blocks
#print axioms Quartic.B1.blocks
#print Quartic.Poles.rev
#print axioms Quartic.Poles.rev
#print Quartic.Common.rev
#print axioms Quartic.Common.rev
#print Quartic.Common.square
#print axioms Quartic.Common.square
#print Quartic.fourth
#print axioms Quartic.fourth
#print Quartic.anchors
#print axioms Quartic.anchors
#print Quartic.Extra.low
#print axioms Quartic.Extra.low
#print Quartic.Extra.rev
#print axioms Quartic.Extra.rev
#print Quartic.Extra.hub
#print axioms Quartic.Extra.hub
#print Quartic.Extra.partner
#print axioms Quartic.Extra.partner
#print Quartic.Extra.unique
#print axioms Quartic.Extra.unique
#print Quartic.B1.Blocks.signs
#print axioms Quartic.B1.Blocks.signs
#print Quartic.B1.Blocks.consistent
#print axioms Quartic.B1.Blocks.consistent
#print Quartic.B1.Blocks.Labels.tip
#print axioms Quartic.B1.Blocks.Labels.tip
#print Quartic.B1.Blocks.label_exists
#print axioms Quartic.B1.Blocks.label_exists
#print Quartic.B1.dye_comm
#print axioms Quartic.B1.dye_comm
#print Quartic.B1.dye_inj
#print axioms Quartic.B1.dye_inj
#print Quartic.B1.dye_diff
#print axioms Quartic.B1.dye_diff
#print Quartic.B1.dye_cover
#print axioms Quartic.B1.dye_cover
#print Quartic.B1.Blocks.Scheme.sym
#print axioms Quartic.B1.Blocks.Scheme.sym
#print Quartic.B1.Blocks.Scheme.common
#print axioms Quartic.B1.Blocks.Scheme.common
#print Quartic.B1.Blocks.Scheme.blank
#print axioms Quartic.B1.Blocks.Scheme.blank
#print Quartic.B1.Blocks.Scheme.spare_dye
#print axioms Quartic.B1.Blocks.Scheme.spare_dye
#print Quartic.B1.Blocks.Scheme.proper
#print axioms Quartic.B1.Blocks.Scheme.proper
#print Quartic.B1.Blocks.repeated
#print axioms Quartic.B1.Blocks.repeated
#print Quartic.B1.Blocks.sameD
#print axioms Quartic.B1.Blocks.sameD
#print Quartic.B1.Blocks.opposite
#print axioms Quartic.B1.Blocks.opposite
#print Quartic.B1.Blocks.opMem
#print axioms Quartic.B1.Blocks.opMem
#print Quartic.B1.Blocks.home
#print axioms Quartic.B1.Blocks.home
#print Quartic.B1.Blocks.outer_unique
#print axioms Quartic.B1.Blocks.outer_unique
#print Quartic.B1.Blocks.outer_change
#print axioms Quartic.B1.Blocks.outer_change
#print Quartic.B1.Blocks.turn
#print axioms Quartic.B1.Blocks.turn
#print Quartic.B1.Blocks.receives
#print axioms Quartic.B1.Blocks.receives
#print Quartic.B1.Blocks.send
#print axioms Quartic.B1.Blocks.send
#print Quartic.B1.Blocks.occupied
#print axioms Quartic.B1.Blocks.occupied
#print Quartic.B1.Blocks.empty_end
#print axioms Quartic.B1.Blocks.empty_end
#print Quartic.B1.Blocks.asymm
#print axioms Quartic.B1.Blocks.asymm
#print Quartic.B1.Blocks.unique_center
#print axioms Quartic.B1.Blocks.unique_center
#print Quartic.B1.Blocks.outer_two
#print axioms Quartic.B1.Blocks.outer_two
#print Quartic.B1.Blocks.full
#print axioms Quartic.B1.Blocks.full
#print Quartic.forced_size
#print axioms Quartic.forced_size
#print Quartic.Growth.prepend
#print axioms Quartic.Growth.prepend
#print Quartic.Growth.turn_ball
#print axioms Quartic.Growth.turn_ball
#print Quartic.Growth.turn_shell
#print axioms Quartic.Growth.turn_shell
#print Quartic.Growth.ball_reach
#print axioms Quartic.Growth.ball_reach
#print Quartic.part_end
#print axioms Quartic.part_end
#print Quartic.stars_bound
#print axioms Quartic.stars_bound
#print Quartic.Triple.ordered
#print axioms Quartic.Triple.ordered
#print Quartic.Triple.read
#print axioms Quartic.Triple.read
#print Quartic.Triple.choose_links
#print axioms Quartic.Triple.choose_links
#print Quartic.Triple.build
#print axioms Quartic.Triple.build
#print Quartic.Triple.small_layout
#print axioms Quartic.Triple.small_layout
#print Quartic.Triple.paint15
#print axioms Quartic.Triple.paint15
#print Quartic.Triple.classification15
#print axioms Quartic.Triple.classification15
#print Quartic.base_case
#print axioms Quartic.base_case
#print Quartic.absorb
#print axioms Quartic.absorb
#print Quartic.reduction_extension
#print axioms Quartic.reduction_extension
#print Quartic.traces
#print axioms Quartic.traces
#print Quartic.reduction_iff
#print axioms Quartic.reduction_iff
#print Quartic.resolved_iff
#print axioms Quartic.resolved_iff
#print Quartic.minimal_iff
#print axioms Quartic.minimal_iff
#print Quartic.Exchange.Demand.rev
#print axioms Quartic.Exchange.Demand.rev
#print Quartic.Exchange.close_equiv
#print axioms Quartic.Exchange.close_equiv
#print Quartic.Exchange.keep
#print axioms Quartic.Exchange.keep
#print Quartic.Exchange.close_live
#print axioms Quartic.Exchange.close_live
#print Quartic.Exchange.diff_edges
#print axioms Quartic.Exchange.diff_edges
#print Quartic.Exchange.repair_layout
#print axioms Quartic.Exchange.repair_layout
#print Quartic.Exchange.cut_law
#print axioms Quartic.Exchange.cut_law
#print Quartic.positive_iff
#print axioms Quartic.positive_iff
#print Quartic.finite_palette
#print axioms Quartic.finite_palette
#print Quartic.results
#print axioms Quartic.results
#print Quartic.if_unbounded
#print axioms Quartic.if_unbounded
#print Quartic.Triple.routing
#print axioms Quartic.Triple.routing
#print Quartic.Triple.ends
#print axioms Quartic.Triple.ends
#print Quartic.Triple.at_most
#print axioms Quartic.Triple.at_most
#print Quartic.Triple.neighbour
#print axioms Quartic.Triple.neighbour
#print Quartic.Triple.sparse
#print axioms Quartic.Triple.sparse
#print Quartic.Family.width
#print axioms Quartic.Family.width
#print Quartic.Tube.long_tube
#print axioms Quartic.Tube.long_tube
#print Quartic.plan
#print axioms Quartic.plan
#print Quartic.Tube.hot_at
#print axioms Quartic.Tube.hot_at
#print Quartic.Tube.frequent
#print axioms Quartic.Tube.frequent
#print Quartic.Tube.full
#print axioms Quartic.Tube.full
#print Quartic.Tube.total
#print axioms Quartic.Tube.total
#print Quartic.Tube.comparison
#print axioms Quartic.Tube.comparison
#print Quartic.Six.Rows.Dart.pin
#print axioms Quartic.Six.Rows.Dart.pin
#print Quartic.Six.Rows.Dart.uniq
#print axioms Quartic.Six.Rows.Dart.uniq
#print Quartic.Six.Rows.Dart.other
#print axioms Quartic.Six.Rows.Dart.other
#print Quartic.Six.Rows.Dart.near
#print axioms Quartic.Six.Rows.Dart.near
#print Quartic.Six.Rows.Dart.next
#print axioms Quartic.Six.Rows.Dart.next
#print Quartic.Six.Rows.ViaO.rev
#print axioms Quartic.Six.Rows.ViaO.rev
#print Quartic.Six.Rows.ViaF.fork
#print axioms Quartic.Six.Rows.ViaF.fork
#print Quartic.Six.Rows.Want.agree
#print axioms Quartic.Six.Rows.Want.agree
#print Quartic.Six.Rows.Requests.agree
#print axioms Quartic.Six.Rows.Requests.agree
#print Quartic.Six.Rows.Requests.unique
#print axioms Quartic.Six.Rows.Requests.unique
#print Quartic.Six.Rows.Requests.away
#print axioms Quartic.Six.Rows.Requests.away
#print Quartic.Six.Rows.Requests.twice
#print axioms Quartic.Six.Rows.Requests.twice
#print Quartic.Six.Rows.Dart.outer
#print axioms Quartic.Six.Rows.Dart.outer
#print Quartic.Six.Rows.Dart.center
#print axioms Quartic.Six.Rows.Dart.center
#print Quartic.Six.Rows.Dart.split
#print axioms Quartic.Six.Rows.Dart.split
#print Quartic.Six.Rows.Dart.fork
#print axioms Quartic.Six.Rows.Dart.fork
#print Quartic.Six.Rows.Weak.live
#print axioms Quartic.Six.Rows.Weak.live
#print Quartic.Six.Rows.Weak.blank
#print axioms Quartic.Six.Rows.Weak.blank
#print Quartic.Six.Rows.Weak.reg
#print axioms Quartic.Six.Rows.Weak.reg
#print Quartic.Six.Rows.Weak.free
#print axioms Quartic.Six.Rows.Weak.free
#print Quartic.Six.Rows.Weak.col
#print axioms Quartic.Six.Rows.Weak.col
#print Quartic.Six.Rows.Weak.apart
#print axioms Quartic.Six.Rows.Weak.apart
#print Quartic.Six.Rows.fullAt
#print axioms Quartic.Six.Rows.fullAt
#print Quartic.Six.Rows.noMix
#print axioms Quartic.Six.Rows.noMix
#print Quartic.Six.Rows.noThird
#print axioms Quartic.Six.Rows.noThird
#print Quartic.Six.Rows.Bare.rot
#print axioms Quartic.Six.Rows.Bare.rot
#print Quartic.Six.Rows.Bare.rev
#print axioms Quartic.Six.Rows.Bare.rev
#print Quartic.Six.Rows.Bare.lone
#print axioms Quartic.Six.Rows.Bare.lone
#print Quartic.Six.Rows.Bare.one
#print axioms Quartic.Six.Rows.Bare.one
#print Quartic.Six.Rows.Bare.headed
#print axioms Quartic.Six.Rows.Bare.headed
#print Quartic.Six.Rows.Bare.bothWeak
#print axioms Quartic.Six.Rows.Bare.bothWeak
#print Quartic.Six.Rows.Bare.someBlank
#print axioms Quartic.Six.Rows.Bare.someBlank
#print Quartic.Six.Rows.Diamond.noWeak
#print axioms Quartic.Six.Rows.Diamond.noWeak
#print Quartic.Six.Rows.Diamond.absent
#print axioms Quartic.Six.Rows.Diamond.absent
#print Quartic.Six.Rows.Diamond.neighboring
#print axioms Quartic.Six.Rows.Diamond.neighboring
#print Quartic.Six.Rows.Diamond.foreign
#print axioms Quartic.Six.Rows.Diamond.foreign
#print Quartic.Six.Rows.Diamond.free
#print axioms Quartic.Six.Rows.Diamond.free
#print Quartic.Six.Rows.diamondFree
#print axioms Quartic.Six.Rows.diamondFree
#print Quartic.Six.Rows.Latin.Excludes.val
#print axioms Quartic.Six.Rows.Latin.Excludes.val
#print Quartic.Six.Rows.rawR
#print axioms Quartic.Six.Rows.rawR
#print Quartic.Six.Rows.rawF
#print axioms Quartic.Six.Rows.rawF
#print Quartic.Six.Rows.Bridge.pin
#print axioms Quartic.Six.Rows.Bridge.pin
#print Quartic.Six.Rows.Bridge.away
#print axioms Quartic.Six.Rows.Bridge.away
#print Quartic.Six.Rows.Bridge.requests
#print axioms Quartic.Six.Rows.Bridge.requests
#print Quartic.Six.Rows.Bridge.free
#print axioms Quartic.Six.Rows.Bridge.free
#print Quartic.Six.sameFar
#print axioms Quartic.Six.sameFar
#print Quartic.Six.Contacts.noCenter
#print axioms Quartic.Six.Contacts.noCenter
#print Quartic.Six.Contacts.shape
#print axioms Quartic.Six.Contacts.shape
#print Quartic.Six.port
#print axioms Quartic.Six.port
#print Quartic.Six.contactFlow
#print axioms Quartic.Six.contactFlow
#print Quartic.Six.Rows.Mixed.cover
#print axioms Quartic.Six.Rows.Mixed.cover
#print Quartic.Six.Rows.usedBoth
#print axioms Quartic.Six.Rows.usedBoth
#print Quartic.Six.Rows.Faces.mixed
#print axioms Quartic.Six.Rows.Faces.mixed
#print Quartic.Six.Rows.Mixed.incident
#print axioms Quartic.Six.Rows.Mixed.incident
#print Quartic.Six.Rows.Diamond.diff
#print axioms Quartic.Six.Rows.Diamond.diff
#print Quartic.Six.Rows.Diamond.inject
#print axioms Quartic.Six.Rows.Diamond.inject
#print Quartic.Six.Rows.Diamond.mixed
#print axioms Quartic.Six.Rows.Diamond.mixed
#print Quartic.Six.Rows.Diamond.turn
#print axioms Quartic.Six.Rows.Diamond.turn
#print Quartic.Six.Rows.Diamond.arm
#print axioms Quartic.Six.Rows.Diamond.arm
#print Quartic.Six.Rows.Diamond.idle
#print axioms Quartic.Six.Rows.Diamond.idle
#print Quartic.Six.Rows.Diamond.regular
#print axioms Quartic.Six.Rows.Diamond.regular
#print Quartic.Six.Rows.Diamond.tips
#print axioms Quartic.Six.Rows.Diamond.tips
#print Quartic.Six.Rows.transport
#print axioms Quartic.Six.Rows.transport
#print Quartic.Six.Rows.carried
#print axioms Quartic.Six.Rows.carried
#print Quartic.Six.Rows.Ends.all
#print axioms Quartic.Six.Rows.Ends.all
#print Quartic.Six.Rows.Ends.reg
#print axioms Quartic.Six.Rows.Ends.reg
#print Quartic.Six.Rows.Ends.noWeak
#print axioms Quartic.Six.Rows.Ends.noWeak
#print Quartic.Six.Rows.Ends.apart
#print axioms Quartic.Six.Rows.Ends.apart
#print Quartic.Six.Rows.Ends.separate
#print axioms Quartic.Six.Rows.Ends.separate
#print Quartic.Six.Rows.endSide
#print axioms Quartic.Six.Rows.endSide
#print Quartic.Six.Rows.endNbr
#print axioms Quartic.Six.Rows.endNbr
#print Quartic.Six.Rows.endSwatch
#print axioms Quartic.Six.Rows.endSwatch
#print Quartic.Six.Rows.Faces.pin
#print axioms Quartic.Six.Rows.Faces.pin
#print Quartic.Six.Rows.Faces.uniq
#print axioms Quartic.Six.Rows.Faces.uniq
#print Quartic.Six.Rows.Faces.back
#print axioms Quartic.Six.Rows.Faces.back
#print Quartic.Six.Rows.Faces.into
#print axioms Quartic.Six.Rows.Faces.into
#print Quartic.Six.Rows.ViaF.faces
#print axioms Quartic.Six.Rows.ViaF.faces
#print Quartic.Six.Rows.ViaF.far
#print axioms Quartic.Six.Rows.ViaF.far
#print Quartic.Six.Rows.ViaF.reverseMixed
#print axioms Quartic.Six.Rows.ViaF.reverseMixed
#print Quartic.Six.Rows.between
#print axioms Quartic.Six.Rows.between
#print Quartic.Six.Rows.twoSides
#print axioms Quartic.Six.Rows.twoSides
#print Quartic.Six.Rows.Mixed.two
#print axioms Quartic.Six.Rows.Mixed.two
#print Quartic.Six.Rows.Mixed.closed
#print axioms Quartic.Six.Rows.Mixed.closed
#print Quartic.Six.Rows.Faces.degree
#print axioms Quartic.Six.Rows.Faces.degree
#print Quartic.Six.Rows.Faces.away
#print axioms Quartic.Six.Rows.Faces.away
#print Quartic.Six.Rows.Faces.sameWeak
#print axioms Quartic.Six.Rows.Faces.sameWeak
#print Quartic.Six.Rows.Faces.notSource
#print axioms Quartic.Six.Rows.Faces.notSource
#print Quartic.Six.extendList
#print axioms Quartic.Six.extendList
#print Quartic.Six.Flow.diff
#print axioms Quartic.Six.Flow.diff
#print Quartic.Six.Flow.four
#print axioms Quartic.Six.Flow.four
#print Quartic.Six.Flow.second
#print axioms Quartic.Six.Flow.second
#print Quartic.Six.Rows.Fork.mate
#print axioms Quartic.Six.Rows.Fork.mate
#print Quartic.Six.Rows.Fork.other
#print axioms Quartic.Six.Rows.Fork.other
#print Quartic.Six.Rows.Fork.eq
#print axioms Quartic.Six.Rows.Fork.eq
#print Quartic.Six.Rows.Fork.back
#print axioms Quartic.Six.Rows.Fork.back
#print Quartic.Six.Rows.Fork.adj
#print axioms Quartic.Six.Rows.Fork.adj
#print Quartic.Six.Rows.Fork.dart
#print axioms Quartic.Six.Rows.Fork.dart
#print Quartic.Six.Rows.Fork.off
#print axioms Quartic.Six.Rows.Fork.off
#print Quartic.Six.Rows.forkP
#print axioms Quartic.Six.Rows.forkP
#print Quartic.Six.Rows.Pin.ink
#print axioms Quartic.Six.Rows.Pin.ink
#print Quartic.Six.Rows.Dart.ink
#print axioms Quartic.Six.Rows.Dart.ink
#print Quartic.Six.Rows.Spine.distinct
#print axioms Quartic.Six.Rows.Spine.distinct
#print Quartic.Six.Rows.Spine.actual
#print axioms Quartic.Six.Rows.Spine.actual
#print Quartic.Six.Rows.Spine.proper
#print axioms Quartic.Six.Rows.Spine.proper
#print Quartic.Six.Rows.Spine.cross
#print axioms Quartic.Six.Rows.Spine.cross
#print Quartic.Six.Rows.Spine.diag
#print axioms Quartic.Six.Rows.Spine.diag
#print Quartic.Six.Rows.Spine.across
#print axioms Quartic.Six.Rows.Spine.across
#print Quartic.Six.Rows.missing
#print axioms Quartic.Six.Rows.missing
#print Quartic.Six.Rows.Draft.free
#print axioms Quartic.Six.Rows.Draft.free
#print Quartic.Six.Rows.signs
#print axioms Quartic.Six.Rows.signs
#print Quartic.Six.Rows.consistent
#print axioms Quartic.Six.Rows.consistent
#print Quartic.Six.Rows.labels
#print axioms Quartic.Six.Rows.labels
#print Quartic.Six.Rows.Labels.small
#print axioms Quartic.Six.Rows.Labels.small
#print Quartic.Six.Rows.Labels.tip
#print axioms Quartic.Six.Rows.Labels.tip
#print Quartic.Six.Rows.sameU
#print axioms Quartic.Six.Rows.sameU
#print Quartic.Six.Rows.oppU
#print axioms Quartic.Six.Rows.oppU
#print Quartic.Six.Rows.inU
#print axioms Quartic.Six.Rows.inU
#print Quartic.Six.Rows.different
#print axioms Quartic.Six.Rows.different
#print Quartic.Six.Rows.regU
#print axioms Quartic.Six.Rows.regU
#print Quartic.Six.Rows.link
#print axioms Quartic.Six.Rows.link
#print Quartic.Six.Rows.simple
#print axioms Quartic.Six.Rows.simple
#print Quartic.Six.Rows.degree
#print axioms Quartic.Six.Rows.degree
#print Quartic.Six.Rows.triInj
#print axioms Quartic.Six.Rows.triInj
#print Quartic.Six.Rows.triMiss
#print axioms Quartic.Six.Rows.triMiss
#print Quartic.Six.Rows.twInj
#print axioms Quartic.Six.Rows.twInj
#print Quartic.Six.Rows.tw2
#print axioms Quartic.Six.Rows.tw2
#print Quartic.Six.Rows.tw0
#print axioms Quartic.Six.Rows.tw0
#print Quartic.Six.Rows.tw1
#print axioms Quartic.Six.Rows.tw1
#print Quartic.Six.Rows.twflip
#print axioms Quartic.Six.Rows.twflip
#print Quartic.Six.Rows.Latin.inside
#print axioms Quartic.Six.Rows.Latin.inside
#print Quartic.Six.Rows.Latin.outer
#print axioms Quartic.Six.Rows.Latin.outer
#print Quartic.Six.Rows.Latin.center
#print axioms Quartic.Six.Rows.Latin.center
#print Quartic.Six.Rows.Latin.point
#print axioms Quartic.Six.Rows.Latin.point
#print Quartic.Six.Rows.Latin.sym
#print axioms Quartic.Six.Rows.Latin.sym
#print Quartic.Six.Rows.Latin.inj
#print axioms Quartic.Six.Rows.Latin.inj
#print Quartic.Six.Rows.Latin.diag
#print axioms Quartic.Six.Rows.Latin.diag
#print Quartic.Six.Rows.endPlan
#print axioms Quartic.Six.Rows.endPlan
#print Quartic.Six.extendLists
#print axioms Quartic.Six.extendLists
#print Quartic.Six.Rows.marks
#print axioms Quartic.Six.Rows.marks
#print Quartic.Six.Rows.Weak.notFork
#print axioms Quartic.Six.Rows.Weak.notFork
#print Quartic.Six.Rows.twoWeak
#print axioms Quartic.Six.Rows.twoWeak
#print Quartic.Six.Rows.Weak.noMix
#print axioms Quartic.Six.Rows.Weak.noMix
#print Quartic.Six.Rows.facesTwo
#print axioms Quartic.Six.Rows.facesTwo
#print Quartic.Six.Rows.banPair
#print axioms Quartic.Six.Rows.banPair
#print Quartic.Six.Rows.slot
#print axioms Quartic.Six.Rows.slot
#print Quartic.Six.shrink
#print axioms Quartic.Six.shrink
#print Quartic.Six.restrict
#print axioms Quartic.Six.restrict
#print Quartic.Six.scopeSimple
#print axioms Quartic.Six.scopeSimple
#print Quartic.Six.localAligned
#print axioms Quartic.Six.localAligned
#print Quartic.Six.Rows.localCarry
#print axioms Quartic.Six.Rows.localCarry
#print Quartic.Six.Rows.localEnds
#print axioms Quartic.Six.Rows.localEnds
#print Quartic.Six.nine
#print axioms Quartic.Six.nine
#print Quartic.Six.doubleCount
#print axioms Quartic.Six.doubleCount
#print Quartic.Six.Rows.outer_two
#print axioms Quartic.Six.Rows.outer_two
#print Quartic.Six.Rows.extOpp
#print axioms Quartic.Six.Rows.extOpp
#print Quartic.Six.Rows.side
#print axioms Quartic.Six.Rows.side
#print Quartic.Six.Rows.outerPin
#print axioms Quartic.Six.Rows.outerPin
#print Quartic.Six.Rows.forkSame
#print axioms Quartic.Six.Rows.forkSame
#print Quartic.Six.Rows.anotherEnd
#print axioms Quartic.Six.Rows.anotherEnd
#print Quartic.Six.Rows.hn0
#print axioms Quartic.Six.Rows.hn0
#print Quartic.Six.Rows.hn1
#print axioms Quartic.Six.Rows.hn1
#print Quartic.Six.Rows.hn5
#print axioms Quartic.Six.Rows.hn5
#print Quartic.Six.Rows.hinj
#print axioms Quartic.Six.Rows.hinj
#print Quartic.Six.Rows.hueInj
#print axioms Quartic.Six.Rows.hueInj
#print Quartic.Six.Rows.hueMiss
#print axioms Quartic.Six.Rows.hueMiss
#print Quartic.Six.Rows.Path.xy
#print axioms Quartic.Six.Rows.Path.xy
#print Quartic.Six.Rows.Path.next
#print axioms Quartic.Six.Rows.Path.next
#print Quartic.Six.Rows.Path.toward
#print axioms Quartic.Six.Rows.Path.toward
#print Quartic.Six.Rows.Path.shared
#print axioms Quartic.Six.Rows.Path.shared
#print Quartic.Six.Rows.Path.outside
#print axioms Quartic.Six.Rows.Path.outside
#print Quartic.Six.Rows.Path.centers
#print axioms Quartic.Six.Rows.Path.centers
#print Quartic.Six.Rows.Path.exit
#print axioms Quartic.Six.Rows.Path.exit
#print Quartic.Six.Rows.Path.atVertex
#print axioms Quartic.Six.Rows.Path.atVertex
#print Quartic.Six.Rows.endsFar
#print axioms Quartic.Six.Rows.endsFar
#print Quartic.Six.Rows.Path.result
#print axioms Quartic.Six.Rows.Path.result
#print Quartic.Six.Rows.endpointLocal
#print axioms Quartic.Six.Rows.endpointLocal
#print Quartic.Six.Rows.endpoint
#print axioms Quartic.Six.Rows.endpoint
#print Quartic.Six.Rows.Pin.flip
#print axioms Quartic.Six.Rows.Pin.flip
#print Quartic.Six.Rows.Pin.live
#print axioms Quartic.Six.Rows.Pin.live
#print Quartic.Six.Rows.Pin.center
#print axioms Quartic.Six.Rows.Pin.center
#print Quartic.Six.Rows.pinMate
#print axioms Quartic.Six.Rows.pinMate
#print Quartic.Six.Rows.used
#print axioms Quartic.Six.Rows.used
#print Quartic.Six.Rows.emptyEnd
#print axioms Quartic.Six.Rows.emptyEnd
#print Quartic.Six.Rows.pinUnique
#print axioms Quartic.Six.Rows.pinUnique
#print Quartic.Six.Rows.outEither
#print axioms Quartic.Six.Rows.outEither
#print Quartic.Six.Rows.forkOuter
#print axioms Quartic.Six.Rows.forkOuter
#print Quartic.Six.Rows.forkPair
#print axioms Quartic.Six.Rows.forkPair
#print Quartic.Six.Rows.forkCenter
#print axioms Quartic.Six.Rows.forkCenter
#print Quartic.Six.Rows.forkDrop
#print axioms Quartic.Six.Rows.forkDrop
#print Quartic.Six.Rows.emptyReg
#print axioms Quartic.Six.Rows.emptyReg
#print Quartic.Six.Rows.regSend
#print axioms Quartic.Six.Rows.regSend
#print Quartic.Six.Rows.regUnique
#print axioms Quartic.Six.Rows.regUnique
#print Quartic.Six.Rows.terminal
#print axioms Quartic.Six.Rows.terminal
#print Quartic.Six.Rows.loss
#print axioms Quartic.Six.Rows.loss
#print Quartic.Six.Rows.thin
#print axioms Quartic.Six.Rows.thin
#print Quartic.Six.Rows.notAcross
#print axioms Quartic.Six.Rows.notAcross
#print Quartic.Six.Rows.Plain.pin
#print axioms Quartic.Six.Rows.Plain.pin
#print Quartic.Six.Rows.Plain.dart
#print axioms Quartic.Six.Rows.Plain.dart
#print Quartic.Six.Rows.Plain.centers
#print axioms Quartic.Six.Rows.Plain.centers
#print Quartic.Six.Rows.Plain.tipZero
#print axioms Quartic.Six.Rows.Plain.tipZero
#print Quartic.Six.Rows.Plain.regular
#print axioms Quartic.Six.Rows.Plain.regular
#print Quartic.Six.Rows.Plain.free
#print axioms Quartic.Six.Rows.Plain.free
#print Quartic.Six.Flow.fresh
#print axioms Quartic.Six.Flow.fresh
#print Quartic.Six.Flow.plan
#print axioms Quartic.Six.Flow.plan
#print Quartic.Six.separated
#print axioms Quartic.Six.separated
#print Quartic.Six.Rows.canonical
#print axioms Quartic.Six.Rows.canonical
#print Quartic.Six.forks
#print axioms Quartic.Six.forks
#print Quartic.Six.sufficient
#print axioms Quartic.Six.sufficient
#print Quartic.Six.classify
#print axioms Quartic.Six.classify
#print Quartic.Six.six
#print axioms Quartic.Six.six
#print Quartic.Six.through
#print axioms Quartic.Six.through
#print Quartic.Six.optimum
#print axioms Quartic.Six.optimum
#print Quartic.Six.rows
#print axioms Quartic.Six.rows
#print Quartic.Six.Rows.np
#print axioms Quartic.Six.Rows.np
#print Quartic.Six.Rows.transfer
#print axioms Quartic.Six.Rows.transfer
#print Quartic.Six.Rows.other
#print axioms Quartic.Six.Rows.other
#print Quartic.Six.Rows.richEq
#print axioms Quartic.Six.Rows.richEq
#print Quartic.Six.Rows.eqRich
#print axioms Quartic.Six.Rows.eqRich
#print Quartic.Six.Rows.exactCol
#print axioms Quartic.Six.Rows.exactCol
#print Quartic.Six.Rows.spare
#print axioms Quartic.Six.Rows.spare
#print Quartic.Six.Rows.reverseCol
#print axioms Quartic.Six.Rows.reverseCol
#print Quartic.Six.Rows.sameD
#print axioms Quartic.Six.Rows.sameD
#print Quartic.Six.Rows.pair
#print axioms Quartic.Six.Rows.pair
#print Quartic.Six.Rows.repeated
#print axioms Quartic.Six.Rows.repeated
#print Quartic.Six.Rows.regOf
#print axioms Quartic.Six.Rows.regOf
#print Quartic.Six.Rows.regSame
#print axioms Quartic.Six.Rows.regSame
#print Quartic.Six.Rows.regLive
#print axioms Quartic.Six.Rows.regLive
#print Quartic.Six.Rows.notPairP
#print axioms Quartic.Six.Rows.notPairP
#print Quartic.Six.Rows.opp
#print axioms Quartic.Six.Rows.opp
#print Quartic.Six.Rows.opposite
#print axioms Quartic.Six.Rows.opposite
#print Quartic.Six.Rows.pOuter
#print axioms Quartic.Six.Rows.pOuter
#print Quartic.Six.Rows.outer_change
#print axioms Quartic.Six.Rows.outer_change
#print Quartic.Six.Rows.turn
#print axioms Quartic.Six.Rows.turn
#print Quartic.Six.Rows.receives
#print axioms Quartic.Six.Rows.receives
#print Quartic.Six.Rows.outer_unique
#print axioms Quartic.Six.Rows.outer_unique
#print Quartic.Six.Rows.Inside.rev
#print axioms Quartic.Six.Rows.Inside.rev
#print Quartic.Six.Rows.Inside.mem
#print axioms Quartic.Six.Rows.Inside.mem
#print Quartic.Six.Rows.Inside.eq
#print axioms Quartic.Six.Rows.Inside.eq
#print Quartic.Six.Rows.Gap.rev
#print axioms Quartic.Six.Rows.Gap.rev
#print Quartic.Six.Rows.Gap.reg
#print axioms Quartic.Six.Rows.Gap.reg
#print Quartic.Six.Rows.Gap.free
#print axioms Quartic.Six.Rows.Gap.free
#print Quartic.Six.Rows.Gap.inn
#print axioms Quartic.Six.Rows.Gap.inn
#print Quartic.Six.Rows.weakOrder
#print axioms Quartic.Six.Rows.weakOrder
#print Quartic.Six.Rows.Rules.px
#print axioms Quartic.Six.Rows.Rules.px
#print Quartic.Six.Rows.Rules.xp
#print axioms Quartic.Six.Rows.Rules.xp
#print Quartic.Six.Rows.Rules.gap
#print axioms Quartic.Six.Rows.Rules.gap
#print Quartic.Six.Rows.Rules.col
#print axioms Quartic.Six.Rows.Rules.col
#print Quartic.Six.Rows.Rules.sym
#print axioms Quartic.Six.Rows.Rules.sym
#print Quartic.Six.Rows.Rules.proper
#print axioms Quartic.Six.Rows.Rules.proper
#print Quartic.Six.Rows.Rules.diagonal
#print axioms Quartic.Six.Rows.Rules.diagonal
#print Quartic.Six.Rows.Rules.through
#print axioms Quartic.Six.Rows.Rules.through
#print Quartic.Six.Rows.Rules.bendCase
#print axioms Quartic.Six.Rows.Rules.bendCase
#print Quartic.Six.Rows.Rules.gaps
#print axioms Quartic.Six.Rows.Rules.gaps
#print Quartic.Six.Rows.Rules.safe
#print axioms Quartic.Six.Rows.Rules.safe
#print Quartic.Six.Rows.Rules.finish
#print axioms Quartic.Six.Rows.Rules.finish
#print Quartic.Six.Table.tip
#print axioms Quartic.Six.Table.tip
#print Quartic.Six.Table.pairZero
#print axioms Quartic.Six.Table.pairZero
#print Quartic.Six.Table.double
#print axioms Quartic.Six.Table.double
#print Quartic.Six.Table.via
#print axioms Quartic.Six.Table.via
#print Quartic.Six.Table.diag
#print axioms Quartic.Six.Table.diag
#print Quartic.Six.Table.safe
#print axioms Quartic.Six.Table.safe
#print Quartic.Six.Table.around
#print axioms Quartic.Six.Table.around
#print Quartic.Six.Table.contact
#print axioms Quartic.Six.Table.contact
#print Quartic.Six.Table.clear
#print axioms Quartic.Six.Table.clear
#print Quartic.Six.Rows.hiLow
#print axioms Quartic.Six.Rows.hiLow
#print Quartic.Six.Rows.plainFree
#print axioms Quartic.Six.Rows.plainFree
#print Quartic.Six.star
#print axioms Quartic.Six.star
#print Quartic.Six.zeroLocal
#print axioms Quartic.Six.zeroLocal
#print Quartic.Six.zero
#print axioms Quartic.Six.zero
#print Quartic.Six.hiInj
#print axioms Quartic.Six.hiInj
#print Quartic.Six.paintCover
#print axioms Quartic.Six.paintCover
#print Quartic.Six.paintInj
#print axioms Quartic.Six.paintInj
#print Quartic.Six.paintAway
#print axioms Quartic.Six.paintAway
#print Quartic.Six.neutral
#print axioms Quartic.Six.neutral
#print Quartic.Six.Via.rev
#print axioms Quartic.Six.Via.rev
#print Quartic.Six.Via.uniq
#print axioms Quartic.Six.Via.uniq
#print Quartic.Six.Table.midVia
#print axioms Quartic.Six.Table.midVia
#print Quartic.Six.Table.onCol
#print axioms Quartic.Six.Table.onCol
#print Quartic.Six.Table.gap
#print axioms Quartic.Six.Table.gap
#print Quartic.Six.Table.altDiff
#print axioms Quartic.Six.Table.altDiff
#print Quartic.Six.Table.midSym
#print axioms Quartic.Six.Table.midSym
#print Quartic.Six.Table.sym
#print axioms Quartic.Six.Table.sym
#print Quartic.Six.Table.spare
#print axioms Quartic.Six.Table.spare
#print Quartic.Six.Table.proper
#print axioms Quartic.Six.Table.proper
#print Quartic.Comb.Interval.base_four
#print axioms Quartic.Comb.Interval.base_four
#print Quartic.Comb.Interval.tooth_four
#print axioms Quartic.Comb.Interval.tooth_four
#print Quartic.Comb.Interval.two
#print axioms Quartic.Comb.Interval.two
#print Quartic.Comb.Interval.hot
#print axioms Quartic.Comb.Interval.hot
#print Quartic.Comb.Interval.mass
#print axioms Quartic.Comb.Interval.mass
#print Quartic.matching_bound
#print axioms Quartic.matching_bound
#print Quartic.rest_simple
#print axioms Quartic.rest_simple
#print Quartic.bundle_peel
#print axioms Quartic.bundle_peel
#print Quartic.Strip.on_slice
#print axioms Quartic.Strip.on_slice
#print Quartic.Strip.Window.take
#print axioms Quartic.Strip.Window.take
#print Quartic.Strip.Window.bound
#print axioms Quartic.Strip.Window.bound
#print Quartic.Strip.Window.bundle
#print axioms Quartic.Strip.Window.bundle
#print Quartic.strip_reduction
#print axioms Quartic.strip_reduction
#print Quartic.critical_strip
#print axioms Quartic.critical_strip
#print Quartic.Quad.rot
#print axioms Quartic.Quad.rot
#print Quartic.Quad.rev
#print axioms Quartic.Quad.rev
#print Quartic.sep
#print axioms Quartic.sep
#print Quartic.flip_link
#print axioms Quartic.flip_link
#print Quartic.invol
#print axioms Quartic.invol
#print Quartic.turn
#print axioms Quartic.turn
#print Quartic.reverse_link
#print axioms Quartic.reverse_link
#print Quartic.corner
#print axioms Quartic.corner
#print Quartic.width
#print axioms Quartic.width
#print Quartic.different
#print axioms Quartic.different
#print Quartic.start
#print axioms Quartic.start
#print Quartic.live_side
#print axioms Quartic.live_side
#print Quartic.LowAt.mono
#print axioms Quartic.LowAt.mono
#print Quartic.SeparatedFour.mono
#print axioms Quartic.SeparatedFour.mono
#print Quartic.three_full
#print axioms Quartic.three_full
#print Quartic.Strip.Near.sym
#print axioms Quartic.Strip.Near.sym
#print Quartic.Strip.cross
#print axioms Quartic.Strip.cross
#print Quartic.Strip.basic
#print axioms Quartic.Strip.basic
#print Quartic.Strip.neigh
#print axioms Quartic.Strip.neigh
#print Quartic.Strip.ordinary
#print axioms Quartic.Strip.ordinary
#print Quartic.Strip.distinct
#print axioms Quartic.Strip.distinct
#print Quartic.Strip.high
#print axioms Quartic.Strip.high
#print Quartic.Strip.low
#print axioms Quartic.Strip.low
#print Quartic.Strip.unique
#print axioms Quartic.Strip.unique
#print Quartic.Strip.outside
#print axioms Quartic.Strip.outside
#print Quartic.Strip.straight
#print axioms Quartic.Strip.straight
#print Quartic.in_support
#print axioms Quartic.in_support
#print Quartic.hop_equiv
#print axioms Quartic.hop_equiv
#print Quartic.part_eq
#print axioms Quartic.part_eq
#print Quartic.own
#print axioms Quartic.own
#print Quartic.part_on
#print axioms Quartic.part_on
#print Quartic.part_nonempty
#print axioms Quartic.part_nonempty
#print Quartic.part_disjoint
#print axioms Quartic.part_disjoint
#print Quartic.part_match
#print axioms Quartic.part_match
#print Quartic.support_joined
#print axioms Quartic.support_joined
#print Quartic.paint_parts
#print axioms Quartic.paint_parts
#print Quartic.extension_mass
#print axioms Quartic.extension_mass
#print Quartic.strip_surplus
#print axioms Quartic.strip_surplus
#print Quartic.volume_mono
#print axioms Quartic.volume_mono
#print Quartic.palette_formula
#print axioms Quartic.palette_formula
#print Quartic.density_palette
#print axioms Quartic.density_palette
#print Quartic.sparse_palette
#print axioms Quartic.sparse_palette
#print Quartic.switches
#print axioms Quartic.switches
#print Quartic.Strip.alternate
#print axioms Quartic.Strip.alternate
#print Quartic.Strip.noThree
#print axioms Quartic.Strip.noThree
#print Quartic.Strip.capacity
#print axioms Quartic.Strip.capacity
#print Quartic.Strip.same
#print axioms Quartic.Strip.same
#print Quartic.Strip.afterJoint
#print axioms Quartic.Strip.afterJoint
#print Quartic.Strip.exclude
#print axioms Quartic.Strip.exclude
#print Quartic.Strip.findCut
#print axioms Quartic.Strip.findCut
#print Quartic.Exchange.obstruction
#print axioms Quartic.Exchange.obstruction
#print Quartic.Exchange.guarded_width
#print axioms Quartic.Exchange.guarded_width
#print Quartic.Exchange.guarded_area
#print axioms Quartic.Exchange.guarded_area
#print Quartic.Exchange.strip_test
#print axioms Quartic.Exchange.strip_test
#print Quartic.no_fan
#print axioms Quartic.no_fan
#print Quartic.load_thin
#print axioms Quartic.load_thin
#print Quartic.select
#print axioms Quartic.select
#print Quartic.lists
#print axioms Quartic.lists
#print Quartic.thin_palette
#print axioms Quartic.thin_palette
#print Quartic.fifteen
#print axioms Quartic.fifteen
#print Quartic.triangle_free
#print axioms Quartic.triangle_free
#print Quartic.Hop.flip
#print axioms Quartic.Hop.flip
#print Quartic.Hop.live
#print axioms Quartic.Hop.live
#print Quartic.Hop.orient
#print axioms Quartic.Hop.orient
#print Quartic.same_ink
#print axioms Quartic.same_ink
#print Quartic.live_end
#print axioms Quartic.live_end
#print Quartic.other_live
#print axioms Quartic.other_live
#print Quartic.track_degree
#print axioms Quartic.track_degree
#print Quartic.ball_live
#print axioms Quartic.ball_live
#print Quartic.pick
#print axioms Quartic.pick
#print Quartic.Triple.Rich.flip
#print axioms Quartic.Triple.Rich.flip
#print Quartic.Triple.Rich.set
#print axioms Quartic.Triple.Rich.set
#print Quartic.Triple.polar_unique
#print axioms Quartic.Triple.polar_unique
#print Quartic.Triple.outside
#print axioms Quartic.Triple.outside
#print Quartic.Triple.one_port
#print axioms Quartic.Triple.one_port
#print Quartic.Triple.local_rotor
#print axioms Quartic.Triple.local_rotor
#print Quartic.Tube.simple
#print axioms Quartic.Tube.simple
#print Quartic.Tube.val
#print axioms Quartic.Tube.val
#print Quartic.Tube.on
#print axioms Quartic.Tube.on
#print Quartic.Tube.three
#print axioms Quartic.Tube.three
#print Quartic.Tube.at_most
#print axioms Quartic.Tube.at_most
#print Quartic.Tube.interior
#print axioms Quartic.Tube.interior
#print Quartic.Tube.bags
#print axioms Quartic.Tube.bags
#print Quartic.Tube.proper
#print axioms Quartic.Tube.proper
#print Quartic.Tube.apart
#print axioms Quartic.Tube.apart
#print Quartic.Tube.horizontal
#print axioms Quartic.Tube.horizontal
#print Quartic.Tube.safe
#print axioms Quartic.Tube.safe
#print Quartic.Tube.five
#print axioms Quartic.Tube.five
#print Quartic.Links.Valid.nf
#print axioms Quartic.Links.Valid.nf
#print Quartic.Links.same_three
#print axioms Quartic.Links.same_three
#print Quartic.Links.Matrix.flip
#print axioms Quartic.Links.Matrix.flip
#print Quartic.Links.Matrix.row
#print axioms Quartic.Links.Matrix.row
#print Quartic.Links.Matrix.trap
#print axioms Quartic.Links.Matrix.trap
#print Quartic.Links.Matrix.column
#print axioms Quartic.Links.Matrix.column
#print Quartic.Links.reverse
#print axioms Quartic.Links.reverse
#print Quartic.Links.read
#print axioms Quartic.Links.read
#print Quartic.Links.Matrix.closed
#print axioms Quartic.Links.Matrix.closed
#print Quartic.Links.Long.unique
#print axioms Quartic.Links.Long.unique
#print Quartic.Exchange.Opp.mono
#print axioms Quartic.Exchange.Opp.mono
#print Quartic.Exchange.Demand.opp
#print axioms Quartic.Exchange.Demand.opp
#print Quartic.Exchange.Twist.mono
#print axioms Quartic.Exchange.Twist.mono
#print Quartic.Exchange.Parallel.no_twist
#print axioms Quartic.Exchange.Parallel.no_twist
#print Quartic.Exchange.Best.joined_close
#print axioms Quartic.Exchange.Best.joined_close
#print Quartic.Exchange.twist_of_clash
#print axioms Quartic.Exchange.twist_of_clash
#print Quartic.Strip.rail_inside
#print axioms Quartic.Strip.rail_inside
#print Quartic.Strip.protected_rail
#print axioms Quartic.Strip.protected_rail
#print Quartic.Strip.two_ports
#print axioms Quartic.Strip.two_ports
#print Quartic.Comb.alt
#print axioms Quartic.Comb.alt
#print Quartic.Comb.retained
#print axioms Quartic.Comb.retained
#print Quartic.Comb.short_rail
#print axioms Quartic.Comb.short_rail
#print Quartic.Comb.short_solution
#print axioms Quartic.Comb.short_solution
#print Quartic.Comb.thirteen
#print axioms Quartic.Comb.thirteen
#print Quartic.Strip.marked
#print axioms Quartic.Strip.marked
#print Quartic.Strip.weighted_four
#print axioms Quartic.Strip.weighted_four
#print Quartic.Strip.weighted_total
#print axioms Quartic.Strip.weighted_total
#print Quartic.family_width
#print axioms Quartic.family_width
#print Quartic.width_palette
#print axioms Quartic.width_palette
#print Quartic.all_widths
#print axioms Quartic.all_widths
#print Quartic.support_size
#print axioms Quartic.support_size
#print Quartic.family_area
#print axioms Quartic.family_area
#print Quartic.area_palette
#print axioms Quartic.area_palette
#print Quartic.Strip.Taken.flip
#print axioms Quartic.Strip.Taken.flip
#print Quartic.Strip.Window.site
#print axioms Quartic.Strip.Window.site
#print Quartic.Strip.Window.eqcol
#print axioms Quartic.Strip.Window.eqcol
#print Quartic.Strip.Window.item_edge
#print axioms Quartic.Strip.Window.item_edge
#print Quartic.Strip.Window.edge
#print axioms Quartic.Strip.Window.edge
#print Quartic.Strip.Window.leftUnique
#print axioms Quartic.Strip.Window.leftUnique
#print Quartic.Strip.Window.rightUnique
#print axioms Quartic.Strip.Window.rightUnique
#print Quartic.Strip.Window.noCross
#print axioms Quartic.Strip.Window.noCross
#print Quartic.Strip.Window.matching
#print axioms Quartic.Strip.Window.matching
#print Quartic.palette_room
#print axioms Quartic.palette_room
#print Quartic.witness_up
#print axioms Quartic.witness_up
#print Quartic.local_obstruction
#print axioms Quartic.local_obstruction
#print Quartic.local_test
#print axioms Quartic.local_test
#print Quartic.mad_bound
#print axioms Quartic.mad_bound
#print Quartic.mad_palette
#print axioms Quartic.mad_palette
#print Quartic.three_one
#print axioms Quartic.three_one
#print Quartic.three_zero_two
#print axioms Quartic.three_zero_two

set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Quartic).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let mut rows : Array String := #[]
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Quartic).isPrefixOf moduleName then
      for ci in info.constants do
        let (_, one) := ((CollectAxioms.collect ci.name).run env).run {}
        let kind := if ci.isTheorem then "theorem" else "other"
        rows := rows.push s!"AX-ROW|{moduleName}|{ci.name}|{kind}|{one.axioms}"
        for ax in one.axioms do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unapproved axiom {ax} at {ci.name}"
  logInfo (String.intercalate "\n" rows.toList)
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  let mut depCount := 0
  for id in state.visited.toList do
    let some ci := env.checked.get.find? id | throwError "Missing dependency {id}"
    if ci.isUnsafe || ci.isPartial then throwError "Nonlogical dependency {id}"
    depCount := depCount + 1
  logInfo m!"PASS transitive safety check of {depCount} kernel constants"
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
