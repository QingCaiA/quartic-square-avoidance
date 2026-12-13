import Quartic
import Lean

open Lean
set_option pp.funBinderTypes true

-- Base.lean
#print Quartic.Proper
#print Quartic.Safe
#print Quartic.Simple
#print Quartic.Free
#print Quartic.AtMost
#print Quartic.Degree
#print Quartic.Index
#print Quartic.Forces

#print Quartic.Quad
#print Quartic.Common
#print Quartic.Small
#print Quartic.CoreFree
#print Quartic.NoFour
#print Quartic.Frame
#print Quartic.NoFan
#print Quartic.Load
#print Quartic.Poles
#print Quartic.Anchor
#print Quartic.Extra
#print Quartic.Switch
#print Quartic.Mark
#print Quartic.outTag
#print Quartic.raw
#print Quartic.Choice
#print Quartic.Meet
#print Quartic.Sparse
#print Quartic.Together
#print Quartic.Link
#print Quartic.side
#print Quartic.limit
#print Quartic.LocalLists
#print Quartic.Layer
#print Quartic.Peel
#print Quartic.Reduces
#print Quartic.Resolved
#print Quartic.Critical
#print Quartic.Minimal
#print Quartic.Block
#print Quartic.Four
#print Quartic.Avoidable

-- Avoid.lean
#check Quartic.rect
#print axioms Quartic.rect
#print Quartic.raw_safe
#print axioms Quartic.raw_safe
#check Quartic.origin
#print axioms Quartic.origin
#check Quartic.spare_support
#print axioms Quartic.spare_support

-- Base.lean
#check Quartic.degree_floor
#print axioms Quartic.degree_floor

-- Block.lean
#check Quartic.Four.sg
#print axioms Quartic.Four.sg
#check Quartic.Four.small
#print axioms Quartic.Four.small
#check Quartic.Four.core
#print axioms Quartic.Four.core
#check Quartic.Four.forces
#print axioms Quartic.Four.forces
#check Quartic.Four.degree
#print axioms Quartic.Four.degree
#check Quartic.Four.tf
#print axioms Quartic.Four.tf
#check Quartic.Four.load
#print axioms Quartic.Four.load
#check Quartic.four_iff
#print axioms Quartic.four_iff
#check Quartic.Four.minimal
#print axioms Quartic.Four.minimal
#print Quartic.sharp_load
#print axioms Quartic.sharp_load

-- Boundary.lean
#check Quartic.adj
#print axioms Quartic.adj
#check Quartic.rim_mem
#print axioms Quartic.rim_mem
#check Quartic.rim_size
#print axioms Quartic.rim_size
#check Quartic.extra_size
#print axioms Quartic.extra_size
#check Quartic.frontier
#print axioms Quartic.frontier

-- Classes.lean
#check Quartic.Over.sym
#print axioms Quartic.Over.sym
#check Quartic.Sparse.fork
#print axioms Quartic.Sparse.fork
#check Quartic.Sparse.join
#print axioms Quartic.Sparse.join
#check Quartic.Together.sym
#print axioms Quartic.Together.sym
#check Quartic.Together.trans
#print axioms Quartic.Together.trans
#check Quartic.inside
#print axioms Quartic.inside
#check Quartic.self
#print axioms Quartic.self
#check Quartic.same
#print axioms Quartic.same
#check Quartic.Step.join
#print axioms Quartic.Step.join
#check Quartic.centre
#print axioms Quartic.centre

-- Classification.lean
#check Quartic.neg_forces
#print axioms Quartic.neg_forces
#check Quartic.Free.possible
#print axioms Quartic.Free.possible
#check Quartic.columns
#print axioms Quartic.columns
#print Quartic.classification
#print axioms Quartic.classification
#check Quartic.small_iff
#print axioms Quartic.small_iff
#check Quartic.enlarge
#print axioms Quartic.enlarge
#print Quartic.necessary
#print axioms Quartic.necessary

-- Collision.lean
#check Quartic.one
#print axioms Quartic.one
#check Quartic.first
#print axioms Quartic.first
#check Quartic.last
#print axioms Quartic.last
#check Quartic.alt
#print axioms Quartic.alt
#check Quartic.rail
#print axioms Quartic.rail
#check Quartic.independent
#print axioms Quartic.independent
#check Quartic.from_edge
#print axioms Quartic.from_edge
#print Quartic.match_class
#print axioms Quartic.match_class

-- Compress.lean
#print Quartic.separated_palette
#print axioms Quartic.separated_palette

-- Count.lean
#check Quartic.hit_bound
#print axioms Quartic.hit_bound
#print Quartic.petals
#print axioms Quartic.petals

-- Critical.lean
#print Quartic.extract
#print axioms Quartic.extract
#print Quartic.residual
#print axioms Quartic.residual

-- Delete.lean
#check Quartic.Frame.down
#print axioms Quartic.Frame.down
#check Quartic.cut_simple
#print axioms Quartic.cut_simple
#check Quartic.away_edges
#print axioms Quartic.away_edges
#check Quartic.put_back
#print axioms Quartic.put_back
#print Quartic.core_palette
#print axioms Quartic.core_palette

-- Extension.lean
#check Quartic.cell_mem
#print axioms Quartic.cell_mem
#check Quartic.live_pair
#print axioms Quartic.live_pair
#check Quartic.proper_sets
#print axioms Quartic.proper_sets
#check Quartic.encode
#print axioms Quartic.encode
#check Quartic.ed
#print axioms Quartic.ed
#check Quartic.extend
#print axioms Quartic.extend
#check Quartic.restrict
#print axioms Quartic.restrict
#print Quartic.peel_iff
#print axioms Quartic.peel_iff

-- Greedy.lean
#check Quartic.assign
#print axioms Quartic.assign
#check Quartic.paint
#print axioms Quartic.paint

-- Hall.lean
#check Quartic.HallMarriageTheorem.hall_cond_of_erase
#print axioms Quartic.HallMarriageTheorem.hall_cond_of_erase
#check Quartic.HallMarriageTheorem.hall_hard_inductive_step_A
#print axioms Quartic.HallMarriageTheorem.hall_hard_inductive_step_A
#check Quartic.HallMarriageTheorem.hall_cond_of_restrict
#print axioms Quartic.HallMarriageTheorem.hall_cond_of_restrict
#check Quartic.HallMarriageTheorem.hall_cond_of_compl
#print axioms Quartic.HallMarriageTheorem.hall_cond_of_compl
#check Quartic.HallMarriageTheorem.hall_hard_inductive_step_B
#print axioms Quartic.HallMarriageTheorem.hall_hard_inductive_step_B
#check Quartic.HallMarriageTheorem.hall_hard_inductive
#print axioms Quartic.HallMarriageTheorem.hall_hard_inductive
#check Quartic.finite_hall
#print axioms Quartic.finite_hall

-- Labels.lean
#check Quartic.tag_swap
#print axioms Quartic.tag_swap
#check Quartic.spare_swap
#print axioms Quartic.spare_swap
#check Quartic.pairs
#print axioms Quartic.pairs
#check Quartic.cancel_pair
#print axioms Quartic.cancel_pair
#check Quartic.extra_tag
#print axioms Quartic.extra_tag
#check Quartic.raw_sym
#print axioms Quartic.raw_sym
#check Quartic.ordinary
#print axioms Quartic.ordinary
#check Quartic.base_tag
#print axioms Quartic.base_tag
#check Quartic.tag_current
#print axioms Quartic.tag_current
#check Quartic.tag_private
#print axioms Quartic.tag_private
#print Quartic.raw_proper
#print axioms Quartic.raw_proper

-- Layers.lean
#check Quartic.Layer.live
#print axioms Quartic.Layer.live
#check Quartic.Layer.fresh
#print axioms Quartic.Layer.fresh
#check Quartic.Layer.step
#print axioms Quartic.Layer.step
#check Quartic.layer_cost
#print axioms Quartic.layer_cost
#check Quartic.thin_layer
#print axioms Quartic.thin_layer
#print Quartic.layer_extension
#print axioms Quartic.layer_extension

-- Obstruction.lean
#print Quartic.overlap
#print axioms Quartic.overlap
#check Quartic.Seven.simple
#print axioms Quartic.Seven.simple
#check Quartic.Seven.degree
#print axioms Quartic.Seven.degree
#check Quartic.Seven.no_four
#print axioms Quartic.Seven.no_four
#check Quartic.Seven.forces
#print axioms Quartic.Seven.forces
#print Quartic.Seven.boundary
#print axioms Quartic.Seven.boundary

-- Owner.lean
#check Quartic.card_two_of_triples
#print axioms Quartic.card_two_of_triples
#check Quartic.owners
#print axioms Quartic.owners

-- Poles.lean
#check Quartic.Poles.rev
#print axioms Quartic.Poles.rev
#check Quartic.Common.rev
#print axioms Quartic.Common.rev
#check Quartic.Common.square
#print axioms Quartic.Common.square
#check Quartic.fourth
#print axioms Quartic.fourth
#check Quartic.anchors
#print axioms Quartic.anchors
#check Quartic.Extra.low
#print axioms Quartic.Extra.low
#check Quartic.Extra.rev
#print axioms Quartic.Extra.rev
#check Quartic.Extra.hub
#print axioms Quartic.Extra.hub
#check Quartic.Extra.partner
#print axioms Quartic.Extra.partner
#check Quartic.Extra.unique
#print axioms Quartic.Extra.unique

-- Reduction.lean
#check Quartic.base_case
#print axioms Quartic.base_case
#check Quartic.absorb
#print axioms Quartic.absorb
#print Quartic.reduction_extension
#print axioms Quartic.reduction_extension
#check Quartic.traces
#print axioms Quartic.traces
#check Quartic.reduction_iff
#print axioms Quartic.reduction_iff
#print Quartic.resolved_iff
#print axioms Quartic.resolved_iff
#print Quartic.minimal_iff
#print axioms Quartic.minimal_iff

-- Select.lean
#check Quartic.plan
#print axioms Quartic.plan

-- Squares.lean
#check Quartic.Quad.rot
#print axioms Quartic.Quad.rot
#check Quartic.Quad.rev
#print axioms Quartic.Quad.rev
#check Quartic.sep
#print axioms Quartic.sep
#check Quartic.flip_link
#print axioms Quartic.flip_link
#check Quartic.invol
#print axioms Quartic.invol
#check Quartic.turn
#print axioms Quartic.turn
#check Quartic.reverse_link
#print axioms Quartic.reverse_link
#check Quartic.corner
#print axioms Quartic.corner
#check Quartic.width
#print axioms Quartic.width
#check Quartic.different
#print axioms Quartic.different
#check Quartic.start
#print axioms Quartic.start
#check Quartic.live_side
#print axioms Quartic.live_side

-- Switch.lean
#print Quartic.switches
#print axioms Quartic.switches

-- Thin.lean
#check Quartic.no_fan
#print axioms Quartic.no_fan
#check Quartic.load_thin
#print axioms Quartic.load_thin
#check Quartic.select
#print axioms Quartic.select
#print Quartic.lists
#print axioms Quartic.lists
#print Quartic.thin_palette
#print axioms Quartic.thin_palette
#check Quartic.fifteen
#print axioms Quartic.fifteen
#print Quartic.triangle_free
#print axioms Quartic.triangle_free

-- Transversal.lean
#print Quartic.pick
#print axioms Quartic.pick

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Quartic).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
