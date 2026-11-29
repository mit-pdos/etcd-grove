/-
The proof of `KvRaft/Spec/.../kvraft/startNodeContract.lean` (#64 M5): `startNode`'s proof (see its header),
the first incarnation from `startLawC` (`startContract`), the node `isNodeSC` (both start laws) and the
`ContractNode` holding it (its field `n`, made read-only).
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.startNodeContract

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem startNodeContract.wp_proof (F : KvFacts GF) (rep : Loc → w64 → IProp GF) (stp : NodeStopper GF) :
    startNodeContract.spec (GF := GF) (hG := hG) F rep stp := by
  intro cfg M f γ N AP R
  wp_start as ⟨#HM, HR, #Hctor, #Hstep, %Htr, #Hstop, #Hstart, #HstartC⟩
  try wp_auto
  -- the stats, their mutex
  generalize «$r0_ptr» = sp
  icases typedPointsto_split _ _ _ $$ «$r0» with Hs0
  simp only [TypedPointsto.typedPointstoDef]
  icases Hs0 with ⟨smu, sc, -⟩
  imod sync.init_Mutex (statsInv sp) ⊤ _ $$ smu [sc] with #Hstats
  · inext
    unfold statsInv
    iexists _
    iexact sc
  ihave #Hstats' : isStats sp $$ []
  · unfold isStats; iexact Hstats
  try wp_auto
  -- the first incarnation
  ihave #Hstart' := HstartC
  iunfold startLawC at Hstart'
  ihave #Hstart1 := Hstart' $$ %sp %f
  iapply wp_fupd
  wp_apply Hstart1 $$ [$Hpkg $HM $HR $Hstats' $Hctor] as %r %tv ⟨%n, #Hrn, #Hrep, #Hn, Hstp⟩
  -- the node, its mutex over the incarnation
  -- (the contract node `c` around it: its field `n`, made read-only)
  generalize «$r0_ptr» = c
  ihave Hcn := typedPointsto_split _ _ _ $$ «$r0»
  simp only [TypedPointsto.typedPointstoDef, named]
  icases Hcn with ⟨Hcn, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hcn with #Hcn
  generalize «$v0_ptr» = nd
  ihave Hnd := typedPointsto_split _ _ _ $$ «$v0»
  simp only [TypedPointsto.typedPointstoDef, named]
  icases Hnd with ⟨Hcfg, Hst, HnewT, Hmu, Hr, Ht, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hcfg with #Hcfg
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Hst with #Hst
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HnewT with #HnewT
  imod sync.init_Mutex (nodeLockInv rep stp nd cfg M γ N cfg.ID') ⊤ _ $$ Hmu [Hr Ht Hstp] with #Hmu
  · inext
    iunfold nodeLockInv
    iexists r, tv, n
    iframe Hr Ht Hstp
    isplitr
    · iexact Hrn
    isplitr
    · imodintro; iexact Hrep
    iexact Hn
  try wp_auto
  imodintro
  iapply HΦ
  iunfold isContractNode
  iexists nd
  iframe Hcn
  iunfold isNodeSC
  iexists cfg, M, sp, f
  isplitr
  · iexact Hcfg
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact HM
  isplitr
  · iexact Hst
  isplitr
  · iexact Hstats'
  isplitr
  · iexact HnewT
  isplitr
  · iexact Hstep
  isplitr
  · ipureintro; exact Htr
  isplitr
  · iexists AP, R
    iframe Hctor Hstop Hstart HstartC
  iexact Hmu

end proof

end kvraft
end EtcdGrove
end Perennial
