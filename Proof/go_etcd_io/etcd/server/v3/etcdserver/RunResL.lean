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
    (∃ rtm : w64, ciRaftTerm B.γ.ci rtm ∗ ⌜C.rn.t0 ≠ W64 0 → rtm ≠ W64 0⌝) ∗
    ciLoadSup C.γr.raft.raft.cl B.γ st ∗
    ⌜loopOk B.γ st ai ∧ uint.Z ai = uint.Z C.ai₀ + A.length ∧ ciJ (ciEff B.γ st.k) C.c₀ g ∧
      uint.Z g ≤ uint.Z (ciEff B.γ st.k) ∧
      lastTermIs A at' ∧
      uint.Z g = uint.Z C.ai₀ + (ghostOf rp A).length ∧ rp.b ≤ A.length ∧
      (∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z C.ai₀ + rp.A₀.length ≤ uint.Z (ciEff B.γ st.k) ∧
      uint.Z C.ai₀ + rp.A₀.length + 1 < 2 ^ 64⌝)

/-- **`applyResStopR` at the start mode** (`applyResStopRL_none`). -/
def applyResStopRL (lent : Option (SrvLent GF)) (K : AuthC) (C : ApplyCtx GF) (rp : RestartPt) (A : List EntryModel) : IProp GF :=
  iprop(∃ (B : ApplyBe GF) (st : ApplyState) (ai at' a t : w64) (cs : Loc) (x : apply.ApplyKV)
      (sa : auth.AuthState) (g : w64),
    ⌜beSucc C.γ C.E B.γ B.E⌝ ∗ isServerC K C.s B.γ C.ci B.TM B.E C.ρ C.γr ∗
    epAppliedIAddr C.ep ↦ ai ∗ epAppliedTAddr C.ep ↦ at' ∗ epConfState C.ep cs ∗
    epCsAt C.ρ.raft (ghostOf rp A) cs ∗
    srvSnapState C.s C.ep C.ms C.γs ai (W64 0) ∗ applyThread B.γ st ∗ applyBackend B.γ C.ci B.b ∗ ciApplying C.ci a t ∗
    srvLgReader C.s ∗ srvBemuReaderAt C.s C.E.γbe C.E.γlv ∗ srvWgReader C.s ∗ mvcc.api.mvccReaders B.E.γ 1 ∗
    srvApplyKVC K C.s B.E C.γw B.γ C.ρ.lw x sa ∗
    srvAppliedOwn C.γr g ∗ appliedLogAt C.γr g x.log ∗ kvRunM C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa ∗
    srvRestRM B.E C.γr rp A ∗ srvRLogLb C.ρ.raft rp.A₀ ∗
    (∃ kv : GoInterface, srvKVAddr C.s ↦□ kv ∗ □ mvcc.api.isMvcc kv B.E.γ ∗ ⌜kv = B.E.kv⌝) ∗
    (∃ w : Nat, srvWTTaken C.wt.cnt w) ∗ acTok K (ciEff B.γ st.k) ∗
    srvSnapOwnL lent C.s C.ci B.E C.γr B.γ g ∗
    ⌜loopOk B.γ st ai ∧ uint.Z ai = uint.Z C.ai₀ + A.length ∧ ciJ (ciEff B.γ st.k) C.c₀ g ∧
      uint.Z g ≤ uint.Z (ciEff B.γ st.k) ∧
      lastTermIs A at' ∧
      uint.Z g = uint.Z C.ai₀ + (ghostOf rp A).length ∧ rp.b ≤ A.length ∧
      (∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z C.ai₀ + rp.A₀.length ≤ uint.Z (ciEff B.γ st.k) ∧
      uint.Z C.ai₀ + rp.A₀.length + 1 < 2 ^ 64⌝)

theorem applyResStopRL_none (K : AuthC) (C : ApplyCtx GF) (rp : RestartPt) (A : List EntryModel) :
    applyResStopRL (GF := GF) none K C rp A = applyResStopR K C rp A := rfl

/-- **`stopCleanupImage.spec` at the start mode** (see the file header). -/
abbrev stopCleanupImage.specL (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    (lent : Option (SrvLent GF)) : Prop :=
  ∀ (K : AuthC) (C : ApplyCtx GF) (rp : RestartPt) (A : List EntryModel) (Er : RNEnv GF)
    (γg : GoNames) (γcx : context.ContextNames) (v : RunFields) (SP : IProp GF)
    (TM : MetaCI → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dd : GoString),
    C.E.authMode = K.mode → C.ρ.rd.kv.au = false →
    (Er.C = srvCM C.ρ C.E C.ai₀ C.c₀ C.x₀ ∧ Er.γr = C.γr ∧
      (uint.Z C.c₀ ≤ uint.Z C.ai₀ ∧ C.rn.pre = [] ∧ C.ai₀ = W64 0)) →
    storage.diskOk →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerC K C.s C.γ C.ci TM C.E C.ρ C.γr ∗
        isRaftNode Er C.rn (srvRAddr C.s) ∗
        srvMemberIDAddr C.s ↦□ C.rn.id ∗
        srvRunFieldsAt C.s C.γr γg γcx v SP ∗
        applyResStopRL lent K C rp A ∗
        srvStop.restL lent C.s cfg C.E C.rn ∗
        srvDataDir C.s dd ∗ srvCfgFieldAddr C.s go!"AutoCompactionRetention" ↦□ W64 0 ∗ srvStopReaders C.E ∗
        srvBootApplied C.ρ ∗
        (∃ x, nodeVacantA C.rn.node.cl C.rn.id x) ∗
        (∃ (S : RaftState) (σ : StorContents), raftState C.rn.node.cl C.rn.id S ∗
          rnWalClosed C.rn (srvRAddr C.s) σ ∗
          ⌜StorageHoldsHF S σ ∧ (C.rn.pre ++ ghostOf rp A).length ≤ σ.commit⌝ ∗
          walBaseIn (C.rn.node.snapLoc C.rn.id) σ (C.rn.pre ++ A).length ∗
          walSnapCert C.rn.node.cl σ ∗
          (∃ l', isCommittedLogLb C.rn.node.cl l' ∗ ⌜σ.b ≤ l'.length ∧ DurAgrees S l'⌝)) ∗
        srvWTPool C.E C.wt ∗ isServerApplyAll C.s C.γr ∗ £ 2 ∗
        dghostVar C.wt.reg DFrac.discard (some γg.run) ∗ goWaited γg }}
      (App (Val (C.s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Cleanup")) (Val #()))
    {{ RET #(); srvStopImgL IL lent C.ρ C.rn dd }}

/-- At the plain mode it is `stopCleanupImage.spec`. -/
theorem stopCleanupImage.specL_none (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    (h : stopCleanupImage.spec (GF := GF) (hG := hG)) : stopCleanupImage.specL (hG := hG) IL none := by
  intro K C rp A Er γg γcx v SP TM cfg dd h1 h2 h3 h4
  rw [srvStop.restL_none, applyResStopRL_none]
  iintro %Φ ⟨#Hpkg, #Hsrv, #Hrn, #Hmid, #Hrf, Hres, ⟨Hclp, Hcsp, Himp⟩, Hrest⟩ HΦ
  wp_apply (h K C rp A Er γg γcx v SP TM cfg dd h1 h2 h3 h4) $$ [$Hpkg $Hsrv $Hrn $Hmid $Hrf $Hres $Hclp $Hcsp $Himp $Hrest]
    as Himg
  iapply HΦ
  rw [srvStopImgL_none]
  iexact Himg

/-- **`applyAll.specBatch` at the start mode** (see the file header). -/
abbrev EtcdServer.applyAll.specBatchL (lent : Option (SrvLent GF)) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (C : AuthC) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (b : GoInterface) (ep ap : Loc) (es : GoSlice)
    (ents : List Loc) (ms : List EntryModel) (f0 : w64) (rac nc : GoChan) (st : ApplyState)
    (ai at0 a t : w64) (cs : Loc) (x : apply.ApplyKV) (sa : auth.AuthState) (A : List EntryModel)
    (mst : Loc) (γs : MemStorNames) (γp : WTNames) (dv : Option NodeH) (γnc : NotifyNames)
    (w : Nat) (nk : GName) (q : Qp) (γn : RNNames GF) (rt : w64) (n : Nat) (rp : RestartPt) (g : w64)
    (rtm : w64),
  (unapplied ai ms = [] ∨ rtMax rtm rt ≠ W64 0) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ciRaftTerm γ.ci rtm ∗
      ⌜E.authMode = C.mode ∧ receiptBound GF ≤ 2 ^ 48 ∧
        (ms = [] ∨ (entriesFrom f0 ms ∧ uint.Z f0 ≤ uint.Z ai + 1)) ∧ uint.Z ai + 1 < 2 ^ 64 ∧
        loopOk γ st ai ∧ logShapeM E.lm (unapplied ai ms) ∧ logPutsOk (unapplied ai ms) ∧
        dvOk ρ.raft γr.kv.c0 dv (ciEff γ st.k) (g + 1) (unapplied ai ms) ∧
        uint.Z ai = A.length ∧ lastTermIs A at0 ∧
        storage.diskOk ∧ uint.Z g ≤ uint.Z (ciEff γ st.k) ∧
        uint.Z (ciEff γ st.k) ≤ uint.Z g ∧ uint.Z g = uint.Z γr.raft.ai0 + (ghostOf rp A).length ∧ γn.node = γr.raft.raft ∧ γr.raft.pre = [] ∧
        (A ++ unapplied ai ms).length = n ∧ γn.snap0 ≤ n ∧ γn.a0 = rp.A₀ ∧
        (clusterNoSnap γr.raft.raft.cl → uint.nat ai ≤ w)⌝ ∗
      isServerC C s γ ci TM E ρ γr ∗ isServerApplyAll s γr ∗ batchWaitOk ρ E ms ∗
      taEntriesAddr ap ↦□ es ∗ taRaftAdvancedCAddr ap ↦□ rac ∗
      rnAdvChan rac (letI := srvStor (GF := GF) ρ.raft.raft
        iprop(nodeAppliedLb ρ.raft.raft.cl nk
          (max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat ∗ nodeCommitLb ρ.raft.raft.cl nk
          (max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat ∗
          srvFrozenRange γs (uint.nat ai + 1)
            ((max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat + 1) ∗
          srvFrozenTerms γs 1 (A ++ unapplied ai ms) ∗
          rnWalHanded γn (max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0)).toNat)) ∗
          taSnapshotAddr ap ↦□ (null : Loc) ∗
      taNotifycAddr ap ↦□ nc ∗ isNotify γnc nc (dvView ρ.raft dv (ghostOf rp (A ++ unapplied ai ms))) ∗
      notifyRcv γnc ∗ es ↦*□ ents ∗ entriesAt ents ms ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗ epCsAt ρ.raft (ghostOf rp A) cs ∗
      srvSnapState s ep mst γs ai (W64 0) ∗ applyThread γ st ∗ applyBackend γ ci b ∗ ciApplying ci a t ∗
      srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗ srvApplyKVC C s E ρ.wait γ ρ.lw x sa ∗ srvAppliedOwn γr g ∗
      appliedLogAt γr g x.log ∗ batchCommittedIdx γr ms ∗ srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗
      kvAppliedM γr.raft γr.kv (ghostOf rp A) x sa ∗ srvRestRM E γr rp A ∗
      kvBatchR γr (ciEff γ st.k) ai rp A (unapplied ai ms) ∗
      dvView ρ.raft dv (ghostOf rp A) ∗ dvRes s ρ.raft dv (A ++ unapplied ai ms) ∗
      srvApRes s γr (ghostOf rp A) ∗
      (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗
      srvSnapDisk s γr ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
      (letI : MemStorReg GF := ⟨γr.raft.raft.reg⟩; srvAttachedMem mst γs γr.raft.raft.cl nk γr.cursor γn.nl γn.snap0) ∗
      rnWalTokA γn (srvRAddr s) q ∗
      taRaftTermAddr ap ↦□ rt ∗ taReplayBatch ap γn rt n ∗ rnRtOk γn rt n ∗ srvMergeAttachment s γr γn ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayCfg ep γr.raft rp.A₀.length A.length ∗
      srvSnapOwnL lent s ci E γr γ g ∗
      acTok C (ciEff γ st.k) ∗
      ciLoadSup γr.raft.raft.cl γ st }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyAll")) (Val #ep))
      (Val #ap))
  {{ RET #();
      ∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
        (st' : ApplyState) (ai' at' a' t' : w64) (cs' : Loc) (g' : w64),
        ⌜beSucc γ E γ' E'⌝ ∗
        ciRaftTerm γ'.ci (if ms.isEmpty then rtm else rtMax rtm rt) ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayCfg ep γr.raft rp.A₀.length (A ++ unapplied ai ms).length ∗ (match dv with | none => iprop(True) | some n => (letI := srvStor (GF := GF) ρ.raft.raft; nodeRunning n ρ.raft.raft.cl srvClusterN (1 : Qp).half)) ∗ isServerC C s γ' ci TM' E' ρ γr ∗ srvApRes s γr (ghostOf rp (A ++ unapplied ai ms)) ∗
        epAppliedIAddr ep ↦ ai' ∗ epAppliedTAddr ep ↦ at' ∗ epConfState ep cs' ∗
        epCsAt ρ.raft (ghostOf rp (A ++ unapplied ai ms)) cs' ∗
        srvSnapState s ep mst γs ai' (W64 0) ∗ applyThread γ' st' ∗ acTok C (ciEff γ' st'.k) ∗ applyBackend γ' ci b' ∗ ciApplying ci a' t' ∗
        srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E'.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗ srvAppliedOwn γr g' ∗ appliedAtLeast γr g' ∗
        srvWTTaken γp.cnt (w + (unapplied ai ms).length) ∗
        (∃ (x' : apply.ApplyKV) (sa' : auth.AuthState), srvApplyKVC C s E' ρ.wait γ' ρ.lw x' sa' ∗
          ⌜entriesStep (ciEff γ st.k) (unapplied ai ms) x x'⌝ ∗ appliedLogAt γr g' x'.log ∗
          kvAppliedM γr.raft γr.kv (ghostOf rp (A ++ unapplied ai ms)) x' sa' ∗
          srvRestRM E' γr rp (A ++ unapplied ai ms)) ∗
        (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝) ∗ rnWalTokA γn (srvRAddr s) q ∗
        srvSnapOwnL lent s ci E' γr γ' g' ∗ ciLoadSup γr.raft.raft.cl γ' st' ∗
        ⌜uint.Z g' = uint.Z γr.raft.ai0 + (ghostOf rp (A ++ unapplied ai ms)).length ∧ loopOk γ' st' ai' ∧
          uint.Z ai' = max (uint.Z ai) (((ms.getLast?).map (fun m => uint.Z m.index)).getD 0) ∧
          (ciEff γ' st'.k = ciEff γ st.k ∨
            uint.Z (ciEff γ' st'.k) = max (uint.Z (ciEff γ st.k)) (uint.Z ai')) ∧
          (uint.Z g ≤ uint.Z (ciEff γ st.k) → uint.Z g' ≤ uint.Z (ciEff γ' st'.k)) ∧
          termAfter at0 (unapplied ai ms) at'⌝ }}

theorem EtcdServer.applyAll.specBatchL_none (h : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG)) :
    EtcdServer.applyAll.specBatchL (hG := hG) none := h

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

end defs

end EtcdGrove
end Perennial
