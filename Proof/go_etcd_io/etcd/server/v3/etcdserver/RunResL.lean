/- Lean-first (no Rocq counterpart).

**`run`'s loop resources and its callees' specs at the start mode** (d4-hsc P10 piece 1, 2026-12-11; the P10 plan,
#92 7608364206, rows 3-5 and 9): the rows `run` threads the snapshot path's resources and the stop's slot through, with
`srvSnapOwnL lent` (`SnapOwnL.lean`) in place of `srvSnapOwn`, and the callee specs `run.wp_proofL` takes:
* `applyResRL` (`EtcdServer__run.lean`'s `applyResR`, moved down to a defs module so that the proof at the mode can
  import it), `applyResStopRL` (`StopShutdown.lean`'s `applyResStopR`);
* `stopCleanupImage.specL IL lent`: `stopCleanupImage.spec` at the mode: the cleanup's rows of the keep
  `srvStop.restL lent` and the done image `srvStopImgL IL lent` (at a lent start the crash stop's leftovers `IL`,
  option (b): piece 3 proves the crash arm; `stopCleanupImage.specL_none` is the plain one);
* `applyAll.specBatchL lent`: `applyAll.specBatch` with `srvSnapOwnL lent` (a batch only passes it through;
  `specBatchL_none`);
* `applyAll.specSnapL lent`: `applyAll.specSnapM` with `srvSnapOwnL lent` in its pre and post (`specSnapL_none`), and
  `applyAll.specSnapCrash L`, its lent instance: the crash-mode snapshot install (proving-2's M6b-6), a callee
  hypothesis here, its statement agreed on #92 and swapped in this module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopShutdown
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`applyResR` at the start mode**: the snapshot path's resources `srvSnapOwnL lent` (at `none` `applyResR`'s text, by
`rfl`; stated there, `EtcdServer__run.lean` being a proof module). -/
def applyResRL (lent : Option (SrvLent GF)) (K : AuthC) (C : ApplyCtx GF) (rp : RestartPt) (A : List EntryModel) : IProp GF :=
  iprop(∃ (B : ApplyBe GF) (st : ApplyState) (ai at' a t : w64) (cs : Loc) (x : apply.ApplyKV)
      (sa : auth.AuthState) (g : w64),
    ⌜beSucc C.γ C.E B.γ B.E⌝ ∗ isServerC K C.s B.γ C.ci B.TM B.E C.ρ C.γr ∗
    epAppliedIAddr C.ep ↦ ai ∗ epAppliedTAddr C.ep ↦ at' ∗ epConfState C.ep cs ∗
    epCsAt C.ρ.raft (ghostOf rp A) cs ∗
    srvSnapState C.s C.ep C.ms C.γs ai (W64 0) ∗ applyThread B.γ st ∗ applyBackend B.γ C.ci B.b ∗ ciApplying C.ci a t ∗
    srvLgReader C.s ∗ srvBemuReaderAt C.s C.E.γbe C.E.γlv ∗ srvWgReader C.s ∗ mvcc.api.mvccReaders B.E.γ 1 ∗
    srvApplyKVC K C.s B.E C.γw B.γ C.ρ.lw x sa ∗
    srvAppliedOwn C.γr g ∗ appliedLogAt C.γr g x.log ∗ kvRunM C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa ∗
    srvRestRM B.E C.γr rp A ∗ srvApRes C.s C.γr (ghostOf rp A) ∗ srvRLogLb C.ρ.raft rp.A₀ ∗
    (∃ kv : GoInterface, srvKVAddr C.s ↦□ kv ∗ □ mvcc.api.isMvcc kv B.E.γ ∗ ⌜kv = B.E.kv⌝) ∗
    rnWalTokA C.rn (srvRAddr C.s) (1 : Qp).half ∗
    (∃ w : Nat, srvWTTaken C.wt.cnt w ∗ ⌜clusterNoSnap C.γr.raft.raft.cl → uint.nat ai ≤ w⌝) ∗
    acTok K (ciEff B.γ st.k) ∗
    srvSnapOwnL lent C.s C.ci B.E C.γr B.γ g ∗ monoNatAuthOwn C.γr.cursor 1 A.length ∗ epReplayCfg C.ep C.γr.raft rp.A₀.length A.length ∗
    -- (keepfix (c) step 2, 2026-12-10) with its facts (`srvRtMirror`: at least the restart's term, its
    -- witness, its certificate of the current backend's opened index)
    (∃ rtm : w64, ciRaftTerm B.γ.ci rtm ∗ ⌜C.rn.t0 ≠ W64 0 → rtm ≠ W64 0⌝ ∗
      srvRtMirror C.γr.raft.raft.cl B.γ.m0.1 C.rn.t0 rtm) ∗
    ciLoadSup C.γr.raft.raft.cl B.γ st ∗
    ⌜loopOk B.γ st ai ∧ uint.Z ai = uint.Z C.ai₀ + A.length ∧ ciJ (ciEff B.γ st.k) C.c₀ g ∧
      uint.Z g ≤ uint.Z (ciEff B.γ st.k) ∧
      lastTermIs A at' ∧
      uint.Z g = uint.Z C.ai₀ + (ghostOf rp A).length ∧ rp.b ≤ A.length ∧
      (∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z C.ai₀ + rp.A₀.length ≤ uint.Z (ciEff B.γ st.k) ∧
      uint.Z C.ai₀ + rp.A₀.length + 1 < 2 ^ 64⌝)

/-- **`applyAll.specSnapM` at the start mode** (see the file header). -/
abbrev EtcdServer.applyAll.specSnapL (lent : Option (SrvLent GF)) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (b : GoInterface) (ep ap : Loc) (es : GoSlice) (sn : Loc)
    (sv : SnapshotM) (rac nc : GoChan) (st : ApplyState) (ai at0 a t : w64) (cs : Loc)
    (x : apply.ApplyKV) (A : List EntryModel) (mst : Loc) (γs : MemStorNames) (γp : WTNames)
    (γnc : NotifyNames) (w : Nat) (nid : w64) (nk : GName) (q : Qp) (γn : RNNames GF) (rt : w64) (n : Nat)
    (sa : auth.AuthState)
    (g : w64) (r0 : apply.RestM) (rtm : w64),
  rtMax rtm rt ≠ W64 0 →
  E.authMode ≠ .any →
  uint.Z ai ≤ uint.Z g → uint.Z g < uint.Z sv.Metadata'.Index' →
  uint.Z sv.Metadata'.Index' < 2 ^ 61 →
  (γr.raft.raft.boot.length : Int) ≤ uint.Z sv.Metadata'.Index' →
  uint.Z g = A.length → uint.Z (ciEff γ st.k) ≤ uint.Z g →
  uint.Z st.p ≤ uint.Z g →
  (∀ k, (r0.mem !! k).map apply.MemberM.peerURLs =
    ((restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A)).mem !! k).map apply.MemberM.peerURLs) →
  γr.raft = ⟨γr.raft.raft, [], W64 0⟩ → γr.kv.c0 = W64 0 →
  γr.kv.ch0 = apply.alarmChain E.authOn false false → γr.kv.log0 = [[], []] →
  γn.node = γr.raft.raft → uint.nat sv.Metadata'.Index' = n → γn.snap0 ≤ n →
  ¬ clusterNoSnap γr.raft.raft.cl →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ciRaftTerm γ.ci rtm ∗
      -- (keepfix (c) step 2, 2026-12-10) its facts (`srvRtMirror`)
      □ srvRtMirror γr.raft.raft.cl γ.m0.1 γn.t0 rtm ∗
      isServerM s γ ci TM E ρ γr ∗ isServerApplyAll s γr ∗ srvMemberIDAddr s ↦□ nid ∗
      taEntriesAddr ap ↦□ es ∗ es ↦*□ ([] : List Loc) ∗
      taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
      (letI := srvStor (GF := GF) γr.raft.raft; iprop(snapshotCert γr.raft.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists) ∗
        nodeSnapLocal γr.raft.raft.cl nid sv.Metadata'.Index')) ∗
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
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗
      srvSnapState s ep mst γs ai (W64 0) ∗ applyThread γ st ∗ applyBackend γ ci b ∗
      ciApplying ci a t ∗ srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
      srvApplyKVM s E ρ.wait γ ρ.lw x sa ∗ srvAppliedOwn γr g ∗ appliedLogAt γr g x.log ∗
      srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ kvAppliedM γr.raft γr.kv A x sa ∗ srvRestRpM E γr A r0 ∗
      srvApRes s γr A ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
      rnWalTokA γn (srvRAddr s) q ∗
      srvSnapOwnL lent s ci E γr γ g ∗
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
        ciRaftTerm γ'.ci (rtMax rtm rt) ∗
        -- (keepfix (c) step 2) its facts at the new backend's opened index
        srvRtMirror γr.raft.raft.cl γ'.m0.1 γn.t0 (rtMax rtm rt) ∗
        monoNatAuthOwn γr.cursor 1 n ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ isServerM s γ' ci TM' E' ρ γr ∗ srvApRes s γr A' ∗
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
        srvSnapOwnL lent s ci E' γr γ' sv.Metadata'.Index' ∗
        ⌜loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
          A <+: A' ∧ (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' ∧
          lastTermIs A' sv.Metadata'.Term'⌝ }}

theorem EtcdServer.applyAll.specSnapL_none (h : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG)) :
    EtcdServer.applyAll.specSnapL (hG := hG) none := h

/-- **`applyAll`'s snapshot spec at a lent first start** (the crash-mode install's statement, the callee hypothesis
named on #92; see the file header): `specSnapL` at `some L`. -/
abbrev EtcdServer.applyAll.specSnapCrash (L : SrvLent GF) : Prop :=
  EtcdServer.applyAll.specSnapL (GF := GF) (hG := hG) (some L)

/-- (P17 merge) `srvSnapDisk_of_RO` at the start mode's bundle (`srvSnapROLent`): the disk side reads only the storage
row, which `srvSnapROL` keeps at any removal fact. -/
theorem srvSnapDisk_of_ROLent (lent : Option (SrvLent GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (γm : GName) (Er : RNEnv GF) (γn : RNNames GF) :
    srvSnapROLent (GF := GF) lent s ci E γr γm ∗ isRaftNode Er γn (srvRAddr s) ⊢ srvSnapDisk s γr := by
  cases lent with
  | none => exact srvSnapDisk_of_RO s ci E γr γm Er γn
  | some L =>
    unfold srvSnapROLent
    iintro ⟨#Hro, #Hrn⟩
    iunfold srvSnapROL at Hro
    icases Hro with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d, %Hp,
      #HL, #Hzl, #HD, #HF, #HFg, #Hvo, #HQ, #HW, #HSs, #HSi, #HH, #HHi, #HSt, -⟩
    iunfold srvSnapDisk
    iexists stp
    iframe HSt

end defs

end EtcdGrove
end Perennial
