/- Lean-first (no Rocq counterpart).

**`s.applyAll(ep, ap)` on a snapshot payload at a crash-mode (lent) member** (M6b-6, d4-hsc, 2026-12-11; DRAFT for
coordinator-E and proving-2, #92): `applyAll.specSnapM` over `srvSnapOwnCrash` (piece 1's `srvSnapOwnL (some L)`), the
live take (`dataLiveTake`) in place of the plain `snapDir_take`, and `applySnapshot.specSnapCrash` as its callee. New
file beside the plain spec (no existing text changes).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapLiveDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **`s.applyAll(ep, ap)` on a snapshot payload at a crash-mode member** (M6b-6; `specSnapM`'s statement, the rows
below changed, every other premise and row the same). The proof takes the image out of the store's snapshot directory
by `dataLiveTake` (at the ticket's ceiling `x0 ≤ max commit0 g < i`), derives the image's facts from its certificate
(`dataImgG`'s `cl.imgC` is `srvImageM`, `hI`) as the plain path does from `snapDir_take`'s, builds the client's payload
at the image, and calls `applySnapshot.specSnapCrash`. Changed from `specSnapM`:
* binders and premises: the data store `S`; the snapshot above raft's restart commit (`γn.commit0 < i`); the store's
  snapshot map the member's; the client's image certificate the server's (`hI`); its index reader (`hIM`);
* pre: `srvSnapOwnCrash … γn.commit0 g` in place of `srvSnapOwn … g`; the client's payload law at a received image;
* post: `srvSnapOwnCrash … γn.commit0 i` in place of `srvSnapOwn … i`. -/
abbrev EtcdServer.applyAll.specSnapCrash : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (b : GoInterface) (ep ap : Loc) (es : GoSlice) (sn : Loc)
    (sv : SnapshotM) (rac nc : GoChan) (st : ApplyState) (ai at0 a t : w64) (cs : Loc)
    (x : apply.ApplyKV) (A : List EntryModel) (mst : Loc) (γs : MemStorNames) (γp : WTNames)
    (γnc : NotifyNames) (w : Nat) (nid : w64) (nk : GName) (q : Qp) (γn : RNNames GF) (rt : w64) (n : Nat)
    (sa : auth.AuthState)
    -- (R2d'a task 4; the swap, 2026-11-06) the ghost applied index `g` (Go's `ai` at most it) and the rest
    -- buckets' image `r0`
    (g : w64) (r0 : apply.RestM) (rtm : w64)
    -- (M6b-6) the data store `S`
    (S : SrvData GF),
  -- (M6b-6) the snapshot above raft's restart commit (`rnRestartOk_winAbove`'s first conjunct, recorded at the
  -- `Ready`'s receive: `rnBusyS`, carried by `rnApSnap`): with `g < i` the live take's `x0 < i`
  γn.commit0 < uint.nat sv.Metadata'.Index' →
  -- (M6b-6) the store's snapshot directory is the member's (raft's snapshot map, `compK`'s `γ.snapLoc id = some dc.γd`)
  γr.raft.raft.snapLoc nid = some S.c.γd →
  -- (M6b-6) the client's image certificate is the server's (`compK`'s, `CompLaws.lean:60`'s `hI`)
  (∀ (j : w64) (Dj : backend.Data), S.cl.imgC j Dj = srvImageM γr.raft.raft j Dj) →
  -- (M6b-6) the client's index reader is the meta bucket's consistent index (`applySnapshot.specSnapCrash`'s `hIM`)
  (∀ (D' : backend.Data) (m : MetaCI), metaIs D' m → S.cl.idx D' = uint.nat m.1) →
  -- (keepfix (c) step 1, sub-goal 2) the raft term mirror after the payload's `SetRaftTerm` not 0 (the
  -- reload stores the snapshot's pair at it)
  rtMax rtm rt ≠ W64 0 →
  -- (F9) a mode the server runs in (the convention: `EtcdServer__apply.lean:44`)
  E.authMode ≠ .any →
  -- the snapshot past the applied index, below `2^61`, at least the boot log
  -- (R2d'a task 4) Go's applied index at most the ghost one, the snapshot strictly above the ghost
  -- one (A8, derived since S1: `rnRestartOk_winAbove`)
  uint.Z ai ≤ uint.Z g → uint.Z g < uint.Z sv.Metadata'.Index' →
  uint.Z sv.Metadata'.Index' < 2 ^ 61 →
  (γr.raft.raft.boot.length : Int) ≤ uint.Z sv.Metadata'.Index' →
  -- the applied log `A` through `ai`, the consistent index at most the applied one
  uint.Z g = A.length → uint.Z (ciEff γ st.k) ≤ uint.Z g →
  -- (d6 round (B) B2, Finding 12's correction; PROPOSED, pending E) the processed-through index at most the ghost
  -- applied one (`run`'s `loopOk`), so at most the snapshot's (`applySnapshot.specSnapM`'s `hp`)
  uint.Z st.p ≤ uint.Z g →
  -- (R2d'a task 4) the image's members have the model's ids (`restReplay_memKeys`); (B6′, 2026-12-04,
  -- coordinator-E #50 7402647883) and their peer URLs (`restReplay_memPeers`), which `applySnapshot`
  -- passes to `RaftCluster.Recover.spec`
  (∀ k, (r0.mem !! k).map apply.MemberM.peerURLs =
    ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A)).mem !! k).map apply.MemberM.peerURLs) →
  -- a fresh cluster's start (`snapRecv_image`'s), in either compaction mode (review R1's F7: a
  -- mode-on committed log has no compaction, `plainLogOn`, so its records are at `-1` in both)
  γr.raft = ⟨γr.raft.raft, [], W64 0⟩ → γr.kv.c0 = W64 0 →
  γr.kv.ch0 = apply.alarmChain E.authOn false false → γr.kv.log0 = [[], []] →
  -- (until the lease-expiry plan's S2–S4, 2026-11-05, also `γr.kv.lg = false`: a cluster that
  -- grants no lease, the lease-grant plan's D2 interim restriction)
  -- the batch's term good for a log at least the snapshot's (the merge's guard)
  γn.node = γr.raft.raft → uint.nat sv.Metadata'.Index' = n → γn.snap0 ≤ n →
  -- (auth-lease S4 item 7b F4) outside the cluster's no-snapshot mode (the payload's, `rnApSnap`): the
  -- snapshot path frees the lessor window
  ¬ clusterNoSnap γr.raft.raft.cl →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      -- (keepfix (c) step 1) the apply thread's mirror of the raft term field
      ciRaftTerm γ.ci rtm ∗
      isServerM s γ ci TM E ρ γr ∗ isServerApplyAll s γr ∗ srvMemberIDAddr s ↦□ nid ∗
      -- the payload (`rnApSnap`'s)
      taEntriesAddr ap ↦□ es ∗ es ↦*□ ([] : List Loc) ∗
      taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
      (letI := srvStor (GF := GF) γr.raft.raft; iprop(snapshotCert γr.raft.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists) ∗
        nodeSnapLocal γr.raft.raft.cl nid sv.Metadata'.Index')) ∗
      -- (sweep repairs 1, W2) the first send's payload: the WAL's records at or above the
      -- snapshot's index (`rnApSnap`'s)
      taNotifycAddr ap ↦□ nc ∗
      isNotify2 γnc nc iprop(∃ (j : Nat) (m : SnapshotMetadataM), walSnapRec γn.wal.h j m ∗ ⌜m.Index' = sv.Metadata'.Index'⌝) iprop(True) ∗
      notifyRcvN γnc 0 ∗
      taRaftAdvancedCAddr ap ↦□ rac ∗
      rnAdvChan rac (letI := srvStor (GF := GF) ρ.raft.raft
        iprop(nodeAppliedLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
          nodeCommitLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
          srvFrozenAt γs (uint.nat sv.Metadata'.Index') ∗
          srvFrozenBelow γs (uint.nat sv.Metadata'.Index') ∗
          rnWalHanded γn (uint.nat sv.Metadata'.Index'))) ∗
      taRaftTermAddr ap ↦□ rt ∗ taReplayField ap ∗ rnRtOk γn rt n ∗ srvMergeAttachment s γr γn ∗ monoNatAuthOwn γr.cursor 1 n ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
      -- the apply thread's resources, as `spec`'s
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗
      srvSnapState s ep mst γs ai (W64 0) ∗ applyThread γ st ∗ applyBackend γ ci b ∗
      ciApplying ci a t ∗ srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
      srvApplyKVM s E ρ.wait γ ρ.lw x sa ∗ srvAppliedOwn γr g ∗ appliedLogAt γr g x.log ∗
      srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ kvAppliedM γr.raft γr.kv A x sa ∗ srvRestRpM E γr A r0 ∗
      srvApRes s γr A ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
      rnWalTokA γn (srvRAddr s) q ∗
      -- the snapshot path's resources (`srvSnapRO`'s configuration rebuild over
      -- `isServerApplyAll`'s two fields)
      -- (auth on: the store's invariant and snapshot clause are `srvSnapRO`'s row
      -- `authSnapKitM`); (restart S6, CP2 route (C)) at the ghost index `g`
      -- (M6b-6) at the crash mode
      srvSnapOwnCrash s ci E γr γ S γn.commit0 g ∗
      -- (M6b-6, D-T1.5; OPEN, see the report) the client's payload at a received image, from its certificate
      □ (∀ (j : w64) (Dj : backend.Data), S.cl.imgC j Dj ==∗ S.cl.KBc Dj Dj) ∗
      -- (J8a-4's, 2026-11-01) `applySnapshot.specSnapM`'s meta reads of the backend it opens, at
      -- the apply names `γ` (`bootOk`'s `#HmetaSnap`, which `run` carries; keepfix (c), S2: `srvMetaSnap`'s
      -- text, at the lock resource `metaTMR` of the server's cluster)
      □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π γB P Ir')) b -∗
          metaSlot γB P b -∗
          applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyAll")) (Val #ep))
      (Val #ap))
  {{ RET #();
      ∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
        (st' : ApplyState) (A' : List EntryModel) (cs' : Loc),
        ⌜beSucc γ E γ' E'⌝ ∗
        -- (keepfix (c) step 1) the mirror after `SetRaftTerm`
        ciRaftTerm γ'.ci (rtMax rtm rt) ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ isServerM s γ' ci TM' E' ρ γr ∗ srvApRes s γr A' ∗
        srvRLogLb γr.raft A' ∗
        epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
        epConfState ep cs' ∗ epCsAt ρ.raft A' cs' ∗
        srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) ∗ applyThread γ' st' ∗
        applyBackend γ' ci b' ∗ ciApplying ci a t ∗
        srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E'.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
        srvAppliedOwn γr sv.Metadata'.Index' ∗ appliedAtLeast γr sv.Metadata'.Index' ∗
        srvWTTaken γp.cnt w ∗
        (∃ x' : apply.ApplyKV, srvApplyKVM s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') ∗
          appliedLogAt γr sv.Metadata'.Index' x'.log ∗
          kvAppliedM γr.raft γr.kv A' x' (kvAuth γr.kv A') ∗ srvRestM E' γr A') ∗
        (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝) ∗ rnWalTokA γn (srvRAddr s) q ∗
        srvSnapOwnCrash s ci E' γr γ' S γn.commit0 sv.Metadata'.Index' ∗
        -- (AR-9, 2026-12-02) loaded (`loopOkL`: the swap's load, `snapSt`)
        ⌜loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
          A <+: A' ∧ (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' ∧
          lastTermIs A' sv.Metadata'.Term'⌝ }}

end spec

end EtcdGrove
end Perennial
