/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MemberMem.lean`
(#85, 2026-12-04). Lean-first.

Under the shared cluster's lock (`isRaftCluster`): the lock invariant's half of the members map and the
caller's (`clusterMem`) agree and make the whole map (`memAt_join`); `c.members[id]` is the member under
`id`, whose clone (`Member.Clone.specVals`) has its values; the map is halved again, one half back to
the lock, one to the caller.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberMem
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.RaftCluster.Member.wp_proofMem
    (hClone : membership.Member.Clone.specVals (GF := GF) (hG := hG)) :
    membership.RaftCluster.Member.specMem (GF := GF) (hG := hG) := by
  intro c mem id mm hid
  wp_start as ⟨#Hrc, Hcm⟩
  iunfold membership.isRaftCluster at Hrc
  iunfold membership.isRaftClusterU at Hrc
  icases Hrc with ⟨%U, %γcv, #Hrc⟩
  iunfold membership.isRaftClusterV at Hrc
  iunfold membership.clusterMem at Hcm
  icases Hcm with ⟨%ms, Hcm⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  icases Hrc with ⟨%γHrc, #Hrc⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInv at Hinv
  icases Hinv with ⟨%ms', %mem', Hmem, %Hsz, Hrest⟩
  icases membership.memAt_join c ms' ms mem' mem $$ [Hmem Hcm] with ⟨%Hag, Hmem⟩
  · iframe
  obtain ⟨h1, h2⟩ := Hag
  subst ms' mem'
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  -- `id`'s member's location
  obtain ⟨vv, Hlk⟩ : ∃ vv, ms !! id = some vv := by
    have hs : (ms !! id).isSome := by rw [Hdom.1 id, hid]; rfl
    exact Option.isSome_iff_exists.1 hs
  wp_auto
  wp_apply wp_map_lookup1 _ _ mp ms id (DFrac.own 1) $$ [$Hmap] as Hmap
  (try wp_auto)
  rw [Hlk]
  simp only [Option.getD_some]
  icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
    (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
      ((mem !! k).getD default)) Hlk).1 $$ Hmems
    with ⟨Hown, Hmclose⟩
  rw [hid]
  simp only [Option.getD_some]
  wp_apply hClone vv 1 mm $$ [Hown]
    as %mc ⟨Hown, %Hmcnn, ⟨%pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩, %Hnn⟩
  · iframe #; iframe Hown
  ihave Hmems := Hmclose $$ [Hown]
  · iexact Hown
  ihave Hmem : membership.memAt (GF := GF) c 1 ms mem $$ [Hfl Hmap Hmems]
  · iunfold membership.memAt
    iexists mp
    iframe
    ipureintro; exact Hdom
  icases membership.memAt_halve c ms mem $$ Hmem with ⟨Hmem, Hcm⟩
  (try wp_auto)
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrest]
  · inext
    iunfold membership.rcLockInv
    iexists ms, mem
    iframe Hmem Hrest
    ipureintro; exact Hsz
  (try wp_auto)
  iapply HΦ
  iexists (go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.mk
    mm.id
    (go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftAttributes.mk pu mm.isLearner)
    (go_etcd_io.etcd.server.v3.etcdserver.api.membership.Attributes.mk mm.name cu))
  isplitl [Hid Hpu Hil Hnm Hcu]
  · iapply typedPointsto_combine _ _ _ Hmcnn
    simp only [TypedPointsto.typedPointstoDef]
    isplitl [Hid]
    · iexact Hid
    isplitl [Hpu Hil]
    · iapply typedPointsto_combine _ _ _ Hnn.1
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl [Hnm Hcu]
    · iapply typedPointsto_combine _ _ _ Hnn.2
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    itrivial
  iframe Hpus Hcus
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  iunfold membership.clusterMem
  iexists ms
  iexact Hcm

end proof

end EtcdGrove
end Perennial
