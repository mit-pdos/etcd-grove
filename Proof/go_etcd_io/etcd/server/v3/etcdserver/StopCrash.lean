/- Lean-first (no Rocq counterpart).

**The server's stop at a lent (crash-mode) first start, option (b)** (P10 piece 3, 2026-12-10; #92 7608364206, rows
8-9 of the scope table). At a lent first start the stop holds less than the graceful image needs: the directories'
halves `RD` (`srvStop.keepL`, `dataHalfK`) instead of `srvRestartDirs`, code's share `bPathQ … srvRowShare` of the
backend path's claim instead of `bPath`, and the stop channels at the crash tag (`isStopChansM … (some i0)`), so that
`Cleanup` gives back `bClosedM … (some i0)` (the inode and `recClosedAt`, the file staying in the commit invariant)
instead of the file. It cannot build `srvDiskImage`; under option (b) the done-escrow holds the leftovers instead
(`srvStopLeft`), which the robust line never reads as a graceful image (`compK.dir (.stopped _) = False`).

* the rows at the first-start mode `lent : Option (IProp GF)` (`MemberDir.srvKeepK`'s: `none` the plain start, `some RD`
  a lent one whose stop keeps the directory row `RD`), each with its plain instance by `rfl`: `srvSnapResL`,
  `srvSnapOwnL` (the inode existential inside the crash arm: a snapshot install changes it), `applyResStopRL`;
* the keep's image part at `RD` (`srvStop.imagePartL`), `srvStop.keepL_split`, `srvStop.image_inputsL`;
* the leftovers `srvStopLeft` and the escrow at the mode, `srvStopImgL`/`srvDoneInvL` (`srvDoneInvL_none`: `srvDoneInv`);
* `stopCleanupImage.specCrash` and its proof `stop_cleanup_crash`: `stop_cleanup_image`'s census and `Cleanup`, with
  no image (no `bPath_join`, no `srvFilesRTA`): the leftovers.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopShutdown
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`srvSnapRes` at the first-start mode**: at `none` `srvSnapRes`; at a lent start `srvSnapResM (some i0)` at some
inode `i0` (by mode, not by inode: a snapshot install opens the new backend at another). -/
def srvSnapResL (lent : Option (IProp GF)) (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) :
    IProp GF :=
  match lent with
  | none => srvSnapRes s E γA cl
  | some _ => iprop(∃ i0 : Fs.Ino, srvSnapResM (some i0) s E γA cl)

theorem srvSnapResL_none (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster) :
    srvSnapResL (GF := GF) none s E γA cl = srvSnapRes s E γA cl := rfl

/-- **`srvSnapOwn` at the first-start mode** (its snapshot path's resources `srvSnapResL lent`). -/
def srvSnapOwnL (lent : Option (IProp GF)) (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai : w64) : IProp GF :=
  iprop(∃ (γm : GName) (c : Nat), srvSnapRO s ci E γr γm ∗ ⌜c ≤ uint.nat ai + 1⌝ ∗
    monoNatAuthOwn γm 1 c ∗ srvSnapResL lent s E γA γr.raft.raft.cl)

theorem srvSnapOwnL_none (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai : w64) :
    srvSnapOwnL (GF := GF) none s ci E γr γA ai = srvSnapOwn s ci E γr γA ai := rfl

/-- **`applyResStopR` at the first-start mode** (its snapshot resources `srvSnapOwnL lent`). -/
def applyResStopRL (lent : Option (IProp GF)) (K : AuthC) (C : ApplyCtx GF) (rp : RestartPt)
    (A : List EntryModel) : IProp GF :=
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

/-- **The keep's image part at the directory row `RD`** (`srvStop.imagePart` with `RD` for `srvRestartDirs
cfg.DataDir'`; not sealed: `srvStop.keepL`'s rows are not). -/
def srvStop.imagePartL (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γrn : RNNames GF) (RD : IProp GF) : IProp GF :=
  iprop((letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
    srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗
    srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ cfg.DedicatedWALDir' ∗
    (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
      ⌜γrn.wal.h.dir = cfg.DedicatedWALDir'⌝) ∗
    (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗
    RD)

/-- **A lent start's keep, split into its consumers' parts** (`srvStop.keep_split`'s, the image's at `RD`). -/
theorem srvStop.keepL_split [raftAsm : go_etcd_io.raft.v3.Assumptions] (s : Loc)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (RD : IProp GF) :
    srvStop.keepL (GF := GF) s cfg E γrn γk RD ⊢
      srvStop.raftPart s γrn γk ∗ srvStop.cleanupPart s E ∗ srvStop.censusPart s E cfg ∗
        srvStop.imagePartL s cfg γrn RD := by
  unfold srvStop.keepL srvStop.imagePartL
  iintro ⟨Hc, Hk, Hl, Ha, Hr, Hret, Hcp, Hreg, Hdd, Hwd, Hst, Hwa, Hrd⟩
  ihave ⟨H1, H2, H3⟩ := srvStop.parts_intro s cfg E γrn γk $$ [Hc Hk Hl Ha Hr Hret Hcp]
  · iframe
  iframe

/-- **The image's inputs at a lent start** (`srvStop.image_inputs` with the row `RD` as kept; the data directory's
field the stop's `dd`). -/
theorem srvStop.image_inputsL (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γrn : RNNames GF) (dd : GoString) (RD : IProp GF) :
    srvStop.imagePartL (GF := GF) s cfg γrn RD ∗ srvDataDir s dd ⊢
      (letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
      (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
        ⌜γrn.wal.h.dir = srvWalDirOf dd⌝) ∗
      (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗ ⌜cfg.DataDir' = dd⌝ ∗ RD := by
  unfold srvStop.imagePartL
  iintro ⟨⟨Hreg, #Hdd, #Hwd, ⟨%st, #Hst, %Hw⟩, Hwa, Hrd⟩, #Hdir⟩
  iunfold srvDataDir at Hdir
  icases Hdir with ⟨#Hdd', #Hwd'⟩
  icombine Hdd Hdd' gives %Heq1
  icombine Hwd Hwd' gives %Heq2
  iframe Hreg Hwa Hrd
  isplitl []
  · iexists st
    iframe Hst
    ipureintro
    rw [Hw, Heq2]
  ipureintro; exact Heq1

/-- **What a lent start's stop leaves** (option (b): the done-escrow's at the crash mode, in place of the graceful
`srvDiskImage`): member `id`'s vacancy, its durable raft state `S` and the closed WAL's files holding `σ` (nothing
purged, maybe torn: `walFilesRT`, at a WAL area in `dd`'s WAL directory, with the area's share), the storage registry's
authority, the closed backend's inode with `Close`'s commit witness at its data `D` (`bClosedM … (some i0)`: the file is
in the commit invariant's stopped side), code's share of the backend path's claim, and the directory row `RD`. Every row
is one the graceful image holds or is made from; none is invented. -/
def srvStopLeft (RD : IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) : IProp GF :=
  iprop((∃ x, nodeVacantA γ.cl id x) ∗
    (∃ (S : RaftState) (σ : StorContents), raftState γ.cl id S ∗ ⌜StorageHoldsHF S σ⌝ ∗
      ∃ (Hs : WalHist) (a : WalA GF) (cid : w64), ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesRT a id cid σ Hs ∗
        (∃ qp, walAreaHeld a qp)) ∗
    (letI : MemStorReg GF := ⟨γ.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
    (∃ (γB : backend.BNames) (i0 : Fs.Ino) (D : backend.Data) (J : Fs.Ino),
      backend.bClosedM γB (some i0) D ∗ backend.bPathQ γB.db (config.backendPathOf dd) srvRowShare J) ∗
    RD)

/-- **What the stop escrows at the first-start mode**: the graceful image at `none`, the leftovers at `some RD`. -/
def srvStopImgL (lent : Option (IProp GF)) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) : IProp GF :=
  match lent with
  | none => srvDiskImage γ ρ id dd
  | some RD => srvStopLeft RD γ id dd

/-- **The done-escrow at the first-start mode** (`srvDoneInvG` at `srvStopImgL lent`). -/
def srvDoneInvL (lent : Option (IProp GF)) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (c : GName) : IProp GF :=
  srvDoneInvG (srvStopImgL lent γ ρ id dd) c

instance srvDoneInvL_persistent (lent : Option (IProp GF)) (γ : SrvRaft) (ρ : ReqNames) (id : w64)
    (dd : GoString) (c : GName) : Persistent (srvDoneInvL (GF := GF) lent γ ρ id dd c) := by
  unfold srvDoneInvL; infer_instance

theorem srvDoneInvL_none (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (c : GName) :
    srvDoneInvL (GF := GF) none γ ρ id dd c = srvDoneInv γ ρ id dd c := rfl

end rows

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Cleanup()` at a lent first start's stop** (`stopCleanupImage.spec` at the mode `some RD`): the same
premises, the apply thread's at the crash mode (`applyResStopRL (some RD)`) and the keep's image part at `RD`
(`srvStop.imagePartL`); the post the leftovers `srvStopLeft` in place of the image. A `Prop`, for `run`'s proof at the
mode. -/
abbrev stopCleanupImage.specCrash : Prop :=
  ∀ (RD : IProp GF) (K : AuthC) (C : ApplyCtx GF) (rp : RestartPt) (A : List EntryModel) (Er : RNEnv GF)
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
        applyResStopRL (some RD) K C rp A ∗
        srvStop.cleanupPart C.s C.E ∗ srvStop.censusPart C.s C.E cfg ∗ srvStop.imagePartL C.s cfg C.rn RD ∗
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
    {{ RET #(); srvStopLeft RD C.ρ.rd.raft.raft C.rn.id dd }}

/-- `stopCleanupImage.specCrash`'s proof: `stop_cleanup_image`'s steps up to `Cleanup` (the census, the stop commit's
request, the auth store closed off) at the crash tag, then the leftovers, with none of the image's steps (no
`bPath_join`: code holds only its share of the path; no `srvFilesRTA`: `Close` left the file in the commit
invariant). Its hypotheses are `stop_cleanup_image`'s less the image's laws (`mvccImage_stop`, `persistent`,
`mvccState_reachable`). -/
theorem stop_cleanup_crash (hCl : EtcdServer.Cleanup.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (hCR : mvcc.api.mvccClosed_rest.law (GF := GF))
    (hj : mvcc.api.mvccBackend_join.law (GF := GF))
    (hTP : srvTermPos_of_cluster.law (GF := GF))
    [authSem : go_etcd_io.etcd.server.v3.auth.Assumptions]
    (hAC : auth.authStore.Close.spec (GF := GF) (hG := hG)) :
    stopCleanupImage.specCrash (GF := GF) (hG := hG) := by
  intro RD K C rp A Er γg γcx v SP TM cfg dd hM hoff hEr hdisk
  iintro %Φ ⟨#Hpkg, #Hsrv0, #Hrn, #Hmidr, #Hrf, Hres, Hclp, Hcsp, Himp, #Hdd, #Hret0, Hrds, #Hba, Hvac,
    ⟨%S, %σ, Hrst, Hwc, %hσ, #Hbi, #Hσc, #Hdag⟩, #Hpool, #Hsa, Hlc, #Hreg, Hwd⟩ HΦ
  ihave %hon : ⌜C.E.authMode.isOn = true⌝ $$ [Hsrv0]
  · iunfold isServerC at Hsrv0
    icases Hsrv0 with ⟨-, -, -, -, -, -, -, %h⟩
    ipureintro; exact h.2
  cases K with
  | off =>
    exfalso
    simp [hM, AuthC.mode, auth.AuthMode.isOn] at hon
  | on γa => ?_
  have hM' : C.E.authMode = .on γa := hM
  unfold applyResStopRL
  icases Hres with ⟨%B, %st, %ai0g, %at', %a, %t, %cs, %x, %sa, %ai, %hB, #Hsrv, -, -, -, -, -, Hst,
    Hab, -, -, Hbr, -, Hrdk, HKV, Hao, #Hlog, Hkr, -, -, #Hkv, -, -, Hso, %hp⟩
  obtain ⟨-, pB, PB, fB, cB, ROB, RWB, γlB, hEB⟩ := hB
  have hBbe : B.E.γbe = C.E.γbe := by rw [hEB]; rfl
  have hBlv : B.E.γlv = C.E.γlv := by rw [hEB]; rfl
  have hBam : B.E.authMode = .on γa := by rw [hEB]; exact hM'
  have hBγ : B.E.γ = C.E.γ := by rw [hEB]; rfl
  ihave #HsrvI := (isServerM_C (AuthC.on γa) C.s B.γ C.ci B.TM B.E C.ρ C.γr).2 $$ Hsrv
  ihave #Hsrv' := Hsrv
  iunfold isServerC at Hsrv'
  icases Hsrv' with ⟨%hρ, #HCI, -, ⟨%vf, #Hf⟩, -⟩
  have hau : C.γr.kv.au = false := by rw [← hρ]; exact hoff
  ihave ⟨%hrev, -⟩ := kvRunM_rev C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa $$ Hkr
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh⟩
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%d, %bh, %lgh, %gx, %Hd, -, #Hbhk, #HhkAt, -⟩
  obtain ⟨hBT, hcK, hhP, hPk, hbo, hbc⟩ := Hd
  obtain ⟨-, -, -, γB, HH, hRO, -, d', _al, _stl, _lp, hBT', hγB, -⟩ := Henv
  have hdd' : d' = d := srvBkTie_inj d' d (hBT'.symm.trans hBT)
  subst d' γB
  ihave #HsrvI' := HsrvI
  iunfold isServerM at HsrvI'
  icases HsrvI' with ⟨-, -, -, -, Hat, -, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, Hki⟩
  ihave #Hkis := srvKVInvsM_true C.s B.E C.γr $$ Hki
  iunfold srvKVInvs at Hkis
  icases Hkis with ⟨#Hkvi, -, #Hrl, #Htie, -, %Hwit, %hNx, -⟩
  ihave #Htp := srvRaftLogInv_termPos hTP _ $$ Hrl
  icases srvStop.cleanup_pieces C.s C.E $$ Hclp with ⟨⟨%lp, #Hlpa, Hlst⟩, #Hcon⟩
  iunfold srvCleanupOn at Hcon
  ihave Hcon' := Hcon $$ %γa %hM'
  icases Hcon' with ⟨%stl, %R, #Hstla, #HaInv⟩
  ihave #Hacl := authCloser_of_inv hAC stl R (.on γa) $$ HaInv
  -- the snapshot path's resources at the crash tag `some i0`
  iunfold srvSnapOwnL at Hso
  icases Hso with ⟨%γm, %cm, -, -, -, Hsr⟩
  simp only [srvSnapResL]
  icases Hsr with ⟨%i0, Hsr⟩
  iunfold srvSnapResM at Hsr
  icases Hsr with ⟨%d2, %al2, %dd2, %hd2, #Hsch, Hhalf, -, #Hdd2, Hpath, -⟩
  have hd2' : d2 = d := srvBkTie_inj d2 d (hd2.symm.trans hBT)
  subst d2
  ihave HKV := (srvApplyKVM_C (AuthC.on γa) C.s B.E C.γw x sa).2 $$ HKV
  iunfold srvApplyKVM at HKV
  iunfold srvApplyKVOn at HKV
  icases HKV with ⟨%ua, -, -, -, Hakv, Hbo, -, HAR, -, -⟩
  icases srvApplyKVW_open B.E ua x $$ Hakv with ⟨%p, %c, -, -, -, Hkb, Hcmo, -⟩
  iunfold apply.kvBk at Hkb
  icases Hkb with ⟨%B2, HmB, Htk, -, HtB⟩
  ihave %HB2 : ⌜B2 = d⌝ $$ [HtB]
  · rw [hBT]; iunfold srvBkTie at HtB; iexact HtB
  subst B2
  iunfold apply.cmpOwn at Hcmo
  icases Hcmo with ⟨Hop, -⟩
  iunfold srvBeOwn at Hbo
  icases Hbo with ⟨%d3, %hd3, Hbe, Hg, -, HbPl, Hrt, Hlv, #Hsh, HrQ, -, -⟩
  have hd3' : d3 = d := srvBkTie_inj d3 d (hd3.symm.trans hBT)
  subst d3
  imod srvShare_lend hj B.E.γ d B.E.γl (B.E.Pk d) $$ Hsh HmB HrQ Htk with HmB
  iunfold applyBackend at Hab
  icases Hab with ⟨-, Hmo⟩
  ihave HoMeta := applyMeta_share B.γ B.b d.γB hbo hbc $$ Hmo
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨-, HoA⟩
  rw [hBbe, hBlv]
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hlc1, -⟩
  ihave #Hrf' := Hrf
  iunfold srvRunFieldsAt at Hrf'
  icases Hrf' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hgok⟩
  iunfold srvGoAttachOk at Hgok
  icases Hgok with ⟨%gch, %gc, -, -, -, #Hginv, -⟩
  imod stop_monitorRT C.E C.wt γg d $$ [Hlc1 Hg Hwd] with ⟨Hg, HoM⟩
  · iframe Hlc1 Hpool Hginv Hreg Hwd Hg
  iunfold srvAuthApplyResB at HAR
  icases HAR with ⟨%stl', %d4, %Pk4, %hd4, #Hsf, Har, -, -⟩
  have hd4' : d4 = d := srvBkTie_inj d4 d (hd4.1.symm.trans hBT)
  subst d4
  ihave Har : authApplyResB (GF := GF) (.on γa) stl' sa d Pk4 B.E.f B.E.RD $$ [Har]
  · rw [← hBam]; iexact Har
  simp only [authApplyResB]
  icases Har with ⟨%hs, %P0, %f0, %T, %be0, Hfu, -, -, Hwh, -, Hpub, Htpa, %Hl, -, -, #Hins, -⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Hown, -⟩
  imod stop_authOpen B.E C.γr γa hs sa stl' T d B.E.RD hBam hau Hl hrev $$ [Hown Hwh Hpub]
    with ⟨HoAuth, %RL, -, -⟩
  · iframe Hrl Hkvi Htie Hown Hwh Hpub Hins
  ihave Hhalf : backend.bOpen d.γB (1 : Qp).half $$ [Hhalf HoAuth]
  · iapply authOpenM_join B.E.authMode d
    rw [hBam]
    simp only [authOpenM]
    iframe Hhalf HoAuth
  icombine Hstla Hsf gives %Hstl
  obtain rfl : stl = stl' := by
    have h := Hstl
    simp only [auth.authIface, interface.mkOk, GoInterface.ok.injEq] at h
    injection h with _ h2
    exact GoGlobalContext.intoVal_inj_loc h2
  -- the census (gap 4)
  iunfold srvRunFieldsAt at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, #Hcpa, #Hcpok, -⟩
  icases srvStop.census_readers hRS C.s C.E cfg v.compactor $$ [Hcsp Hcpa Hret0] with ⟨%hcp, Hcr0⟩
  · iframe Hcsp Hcpa Hret0
  iunfold srvStopReaders at Hrds
  rw [hBγ] at *
  ihave Hrs := (hRS C.E.γ (srvKeepRdN + 1) srvRevokePoolN).2 $$ [Hcr0 Hrds]
  · iframe Hcr0 Hrds
  ihave Hrs := (hRS C.E.γ (srvKeepRdN + 1 + srvRevokePoolN) 1).2 $$ [Hrs Hrdk]
  · iframe Hrs Hrdk
  rw [srvKeepRdN_total]
  ihave Hwand : iprop(mvcc.api.mvccClosed C.E.γ ∗ mvcc.api.mvccReaders C.E.γ mvcc.api.mvccReaderN ∗
        mvcc.api.mvccBackend C.E.γ 1 (mvcc.api.etcdStorage d) (B.E.Pk d) ∗ backend.bOpen d.γB backend.rdOpen ={⊤}=∗
      backend.bOpen d.γB 1 ∗ mvcc.api.mvccBackend C.E.γ 1 (mvcc.api.etcdStorage d) (B.E.Pk d))
    $$ [HoA HoM Hhalf HbPl HoMeta]
  · iintro ⟨Hc, Hr, Hm, HoB⟩
    ihave HbPl := backend.bkRPool_shares _ _ _ $$ [HbPl HoMeta HoB]
    · iframe HbPl HoMeta HoB
    icases HbPl with ⟨-, HoPs⟩
    ihave Hw := stop_census_open hCR C.E.γ d 1 (B.E.Pk d) $$ [HoA HoM Hhalf HoPs]
    · iframe HoA HoM Hhalf HoPs
    iapply Hw
    iframe Hc Hr Hm
  -- the stop commit's request (`commitReq_freeze`)
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  iunfold srvStopChansM at Hsch
  icases Hsch with ⟨#HB, #HSC⟩
  ihave #Hnh := isBackendNH_of_hooksAt d.γB d.P (mvcc.api.mvccW d.gx)
    (batchLockInv B.γ (metaTMR C.γr.raft.raft.cl B.γ.ph d.γB d.P)) d.be (storage.hooksIface bh) $$ [HB HhkAt]
  · iframe #
  iunfold isServerCI at HCI
  icases HCI with ⟨-, #Hci, #Hinv, -⟩
  ihave #Hreq := commitReq_freeze (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe C.γr.raft.raft.cl B.γ C.ci
    d.γB d.P
    (mvcc.api.mvccW d.gx) d.be bh lgh hcK hhP st hp.1.1 (srvLink C.γr.raft.raft C.ρ.lw)
    $$ [Hspkg Hbpkg Hschpkg Hcipkg Hbhk Hnh HB Hci Htp Hinv]
  · iframe #
  icases Hkv with ⟨%kv, #Hkva, #HisKV, %HkvE⟩
  -- `s.Cleanup()`, at the crash tag `some i0`
  iapply wp_fupd
  wp_apply hCl C.s lp kv C.E.γ 1 (B.E.Pk d) stl (auth.tpAdmin stl (.on γa)) C.E.γbe C.E.γlv d
      (DFrac.own (1 : Qp).half.half.half) (mvcc.api.mvccW d.gx)
      (batchLockInv B.γ (metaTMR C.γr.raft.raft.cl B.γ.ph d.γB d.P)) v.compactor (applyThread B.γ st) (freezeY B.γ st)
      (some i0)
    $$ [Hlst Hop Hrs HmB Hbr Hbe Hg Hlv Hwand Hst Htpa]
    as ⟨-, -, -, -, -, -, %D, -, Hfile⟩
  · rw [hcp]
    iframe Hlpa Hlst Hkva HisKV Hop Hrs HmB Hstla Hacl Htpa Hbr Hbe Hg Hlv HB HSC Hwand Hst Hreq Hcpa Hcpok
  icases Hfile with (Hcd | %hbad)
  rotate_left
  · exact absurd hdisk.2.2.2 hbad
  -- raft's names: the raft wrapper's
  ihave #Hrn' := Hrn
  iunfold isRaftNode at Hrn'
  icases Hrn' with ⟨%_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, #Henv, -⟩
  iunfold rnEnvOk at Henv
  icases Henv with ⟨-, %hraft, -⟩
  have hγ : C.γr.raft.raft = C.rn.node := by rw [← hEr.2.1]; exact hraft.1
  -- the keep's image part: the registry, the WAL's directory and area, `RD`
  icases srvStop.image_inputsL C.s cfg C.rn dd RD $$ [Himp Hdd] with
    ⟨⟨%M, HM, HMc⟩, ⟨%st', #Hst', %hwd⟩, Hwarea, -, HRD⟩
  · iframe Himp Hdd
  iunfold rnWalClosed at Hwc
  icases Hwc with ⟨%st2, #Hst2, Hw⟩
  iunfold rnWalClosedW at Hw
  icases Hw with ⟨%cidw, %Hsw, Hw, ⟨%Hidx, %Hcl, %Hcm⟩, -⟩
  ihave Hw := walFilesAt_walFilesRT _ _ _ _ _ Hidx Hcl Hcm $$ Hw
  -- the backend path's claim at the stop's data directory
  iunfold srvDataDir at Hdd
  icases Hdd with ⟨#Hdd1, -⟩
  icombine Hdd1 Hdd2 gives %hddeq
  subst hddeq
  iunfold srvBkPathM at Hpath
  icases Hpath with ⟨%J, Hpath⟩
  imodintro
  iapply HΦ
  iunfold srvStopLeft
  rw [hρ, hγ]
  iframe Hvac HRD
  isplitl [Hrst Hw Hwarea]
  · iexists S, σ
    iframe Hrst
    isplitr
    · ipureintro; exact hσ.1
    iexists Hsw, C.rn.wal.h.toWalA, cidw
    iframe Hw Hwarea
    ipureintro; exact hwd
  isplitl [HM HMc]
  · iexists M; iframe HM HMc
  iexists d.γB, i0, D, J
  iframe Hcd Hpath

end proof

end EtcdGrove
end Perennial
