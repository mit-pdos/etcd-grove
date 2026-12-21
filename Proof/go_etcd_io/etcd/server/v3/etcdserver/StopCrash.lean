/- Lean-first (no Rocq counterpart).

**The server's stop at a lent (crash-mode) first start, option (b)** (P10 piece 3, 2026-12-10; #92 7608364206, rows
8-9 of the scope table). At a lent first start the stop holds less than the graceful image needs: the directories'
halves `L.RD` (`srvStop.keepL`, `dataHalfK`) instead of `srvRestartDirs`, code's share `bPathQ … srvRowShare` of the
backend path's claim instead of `bPath`, and the stop channels at the crash tag (`isStopChansM … (some i0)`), so that
`Cleanup` gives back `bClosedM … (some i0)` (the inode and `recClosedAt`, the file staying in the commit invariant)
instead of the file. It cannot build `srvDiskImage`; under option (b) the done-escrow holds the leftovers instead
(`srvStopLeft`, piece 1's `srvStopImgL`'s `IL`), which the robust line never reads as a graceful image
(`compK.dir (.stopped _) = False`).

Over piece 1's rows at the start mode `lent : Option (SrvLent GF)` (`SnapOwnL.lean`, `StopShutdown.lean`):
* `srvStop.image_inputsL`: the cleanup's rows of a lent start's keep (`srvStop.restL (some L)`) as `Cleanup`, the census
  and the leftovers take them;
* `srvStopLeft L γr γrn dd`, the leftovers;
* `stopCleanupImage.specCrash` (`stopCleanupImage.spec (some L) srvStopLeft` at every `L`) and its proof
  `stop_cleanup_crash`: `stop_cleanup_image`'s census and `Cleanup`, with no image (no `bPath_join`, no `srvFilesRTA`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopShutdown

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

/-- **The cleanup's rows of a lent start's keep, at the data directory `dd`** (`srvStop.image_inputs` with the row
`L.RD` as kept, and `Cleanup`'s and the census's sealed parts, `srvStop.cleanupCensus_intro`): the storage registry's
authority, the raft wrapper's storage writing the WAL in `srvWalDirOf dd`, the WAL area's share, and `L.RD`. -/
theorem srvStop.image_inputsL (L : SrvLent GF) (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (dd : GoString) :
    srvStop.restL (GF := GF) (some L) s cfg E γrn ∗ srvDataDir s dd ⊢
      srvStop.cleanupPart s E ∗ srvStop.censusPart s E cfg ∗
      (letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
      (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
        ⌜γrn.wal.h.dir = srvWalDirOf dd⌝) ∗
      (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗ L.RD := by
  unfold srvStop.restL
  iintro ⟨⟨Hl, Ha, Hr, Hret, Hcp, Hreg, #Hdd, #Hwd, ⟨%st, #Hst, %Hw⟩, Hwa, Hrd⟩, #Hdir⟩
  iunfold srvDataDir at Hdir
  icases Hdir with ⟨-, #Hwd'⟩
  icombine Hwd Hwd' gives %Heq2
  ihave ⟨H1, H2⟩ := srvStop.cleanupCensus_intro s cfg E $$ [Hl Ha Hr Hret Hcp]
  · iframe
  iframe H1 H2 Hreg Hwa Hrd
  iexists st
  iframe Hst
  ipureintro
  rw [Hw, Heq2]

/-- **What a lent start's stop leaves** (option (b): the done-escrow's at the crash mode, piece 1's `srvStopImgL`'s
`IL`, in place of the graceful `srvDiskImage`), at the read names `γr` and the raft wrapper's names `γrn`: the member's
vacancy, its durable raft state `S` and the closed WAL's files holding `σ` (nothing purged, maybe torn: `walFilesRT`, at
a WAL area in `dd`'s WAL directory, with the area's share), the storage registry's authority, the closed backend's inode
with `Close`'s commit witness at its data `D` (`bClosedM … (some i0)`: the file is in the commit invariant's stopped
side), the path or live cell in directory `J`, the install's ticket `L.Tk γB i0 J g` at the stop's ghost
applied index `g` (unopened, as the stop got it), and the directory row `L.RD`. Every row is one the stop holds; none is invented. -/
def srvStopLeft (L : SrvLent GF) (γr : ReadNames) (γrn : RNNames GF) (dd : GoString) : IProp GF :=
  iprop((∃ x, nodeVacantA γr.raft.raft.cl γrn.id x) ∗
    (∃ (S : RaftState) (σ : StorContents), raftState γr.raft.raft.cl γrn.id S ∗ ⌜StorageHoldsHF S σ⌝ ∗
      ∃ (Hs : WalHist) (a : WalA GF) (cid : w64), ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesRT a γrn.id cid σ Hs ∗
        (∃ qp, walAreaHeld a qp)) ∗
    (letI : MemStorReg GF := ⟨γr.raft.raft.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
    (∃ (γB : backend.BNames) (i0 : Fs.Ino) (D : backend.Data) (J : Fs.Ino) (g : w64),
      backend.bClosedM γB (some i0) D ∗
      (match L.dfSlot with
       | none => backend.bPathQ γB.db (config.backendPathOf dd) srvRowShare J
       | some slot => iprop(∃ (s : Loc) (γbe γlv : GName), slot s γbe γlv dd J)) ∗
      L.Tk γB i0 J g) ∗
    L.RD)

end rows

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.Cleanup()` at a lent first start's stop** (`stopCleanupImage.spec` at the mode `some L`, the done image the
leftovers `srvStopLeft`): `stopCleanupImage.spec`'s premises with the apply thread's at the crash mode
(`applyResStopRL (some L)`) and the keep's cleanup rows `srvStop.restL (some L)`. A `Prop`, for `run`'s proof at the mode. -/
abbrev stopCleanupImage.specCrash
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 stop path") the server's families (`stopCleanupImage.spec`'s)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 run channel and row") the applier's channel and backend row (`applyResStopRL`'s)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : Prop :=
  ∀ L : SrvLent GF, stopCleanupImage.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo CIPc HkS TMt Chan be
    TMht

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
    (hAC : auth.authStore.Close.spec (GF := GF) (hG := hG))
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 stop path") the server's families and the stop commit's freeze law at them
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, the freeze law at it
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag)
    (hFz : ∀ cl tag, tmFreezeLawH (GF := GF) (hG := hG) cl (TMt cl tag) (CIPc cl) (TMht cl tag) := by
      exact fun cl _ => tmFreezeLawH_of (tmFreezeLaw_default cl _ (fun _ _ _ _ _ => by iintro H; iexact H)))
    -- (ledger "Amendment D1 run channel and row") the applier's channel and backend row (`applyResStopRL`'s)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 run row at stop") the row's quarter and its view at the stop (the `carry` dropped);
    -- defaults the physical row's (no image here: the row's quarter is left with the row)
    (rowOwn : mvcc.api.MvccName → mvcc.KBReal → IProp GF := srvShareQ)
    (hRowV : ∀ s E lw, be s E lw ⊢ srvBeOwnLent (GF := GF) s E lw ∗ ∃ d : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ rowOwn E.γ d := by
      exact fun s E lw => srvBeOwn_stopView s E lw) :
    stopCleanupImage.specCrash (GF := GF) (hG := hG) links prs qo CIPc HkS TMt Chan be TMht := by
  intro L K C k0 rp A Er γg γcx v SP TM cfg dd tag0 hM hoff hEr hdisk
  iintro %Φ ⟨#Hpkg, #Hsrv0, #Hrn, #Hmidr, #Hrf, Hres, Hrest, #Hdd, Hrds, #Hba, Hvac,
    ⟨%S, %σ, Hrst, Hwc, %hσ, #Hbi, #Hσc, #Hdag⟩, #Hpool, #Hsa, Hlc, #Hreg, Hwd⟩ HΦ
  -- the keep's cleanup rows: `Cleanup`'s and the census's parts, the registry, the WAL's directory and area, `L.RD`
  icases srvStop.image_inputsL L C.s cfg C.E C.rn dd $$ [Hrest Hdd] with
    ⟨Hclp, Hcsp, ⟨%M, HM, HMc⟩, ⟨%st', #Hst', %hwd⟩, Hwarea, HRD⟩
  · iframe Hrest Hdd
  ihave %hon : ⌜C.E.authMode.isOn = true⌝ $$ [Hsrv0]
  · iunfold isServerC at Hsrv0
    icases Hsrv0 with ⟨-, -, -, -, -, -, -, -, %h, -⟩
    ipureintro; exact h
  cases K with
  | off =>
    exfalso
    simp [hM, AuthC.mode, auth.AuthMode.isOn] at hon
  | on γa => ?_
  have hM' : C.E.authMode = .on γa := hM
  unfold applyResStopRL
  icases Hres with ⟨%B, %tag, %st, %ai0g, %at', %a, %t, %cs, %x, %sa, %ai, %hB, #Hsrv, -, -, -, -, -, Hst,
    Hab, -, -, Hbr, -, Hrdk, HKV, Hao, #Hlog, Hkr, -, -, #Hkv, -, -, Hso, %hp⟩
  obtain ⟨-, pB, PB, fB, cB, ROB, RWB, γlB, γkB, γoB, PrBB, hEB⟩ := hB
  have hBbe : B.E.γbe = C.E.γbe := by rw [hEB]; rfl
  have hBlv : B.E.γlv = C.E.γlv := by rw [hEB]; rfl
  have hBam : B.E.authMode = .on γa := by rw [hEB]; exact hM'
  have hBγ : B.E.γ = C.E.γ := by rw [hEB]; rfl
  ihave #HsrvI := (isServerM_C (AuthC.on γa) C.s B.γ C.ci B.TM B.E C.ρ C.γr (links C.γr k0 C.ρ.lw) (prs C.γr k0 B.γ.ph.ls)
    (CIPc C.γr.raft.raft.cl) HkS (TMt C.γr.raft.raft.cl tag) _).2 $$ Hsrv
  ihave #Hsrv' := Hsrv
  iunfold isServerC at Hsrv'
  icases Hsrv' with ⟨%hρ, #HCI, -, ⟨%vf, #Hf⟩, -⟩
  have hau : C.γr.kv.au = false := by rw [← hρ]; exact hoff
  ihave ⟨%hrev, -⟩ := kvRunM_rev C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa $$ Hkr
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh, -⟩
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%d, %bh, %lgh, %gx, %Hd, -, #Hbhk, #HhkAt, -⟩
  obtain ⟨hBT, hcK, hhP, hPk, hbo, hbc, hγck, -⟩ := Hd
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
  rw [srvSnapOwnL.eq_2, srvSnapResL.eq_2]
  icases Hso with ⟨-, -, Hsr⟩
  icases Hsr with ⟨%i0, %J, %d2, %al2, %dd2, %hd2, #Hsch, Hhalf, -, #Hdd2, Hpath, -, -, HTk⟩
  have hd2' : d2 = d := srvBkTie_inj d2 d (hd2.symm.trans hBT)
  subst d2
  ihave HKV := (srvApplyKVM_C (AuthC.on γa) C.s B.E C.γw x sa (be C.s B.E C.ρ.lw) (Chan B.γ C.ρ.lw)).2 $$ HKV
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
  icases hRowV C.s B.E C.ρ.lw $$ Hbo with ⟨Hbo, -⟩
  iunfold srvBeOwnLent at Hbo
  icases Hbo with ⟨%d3, %hd3, Hbe, Hg, -, HbPl, Hrt, Hlv, #Hsh, -, -⟩
  have hd3' : d3 = d := srvBkTie_inj d3 d (hd3.symm.trans hBT)
  subst d3
  imod srvShare_lendThree hj B.E.γ d B.E.γl (B.E.Pk d) $$ Hsh HmB Htk with HmB
  iunfold applyBackend at Hab
  icases Hab with ⟨-, Hmo⟩
  ihave HoMeta := applyMeta_share B.γ B.b d.γB hbo hbc $$ Hmo
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨-, HoA⟩
  rw [hBbe, hBlv]
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hlc1, -⟩
  ihave #Hrf' := Hrf
  iunfold srvRunFieldsAt at Hrf'
  icases Hrf' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hgok, -⟩
  iunfold srvGoAttachOk at Hgok
  icases Hgok with ⟨%gch, %gc, -, -, -, #Hginv, -⟩
  imod stop_monitorRT C.E C.wt γg d $$ [Hlc1 Hg Hwd] with ⟨Hg, HoM⟩
  · iframe Hlc1 Hpool Hginv Hreg Hwd Hg
  iunfold srvAuthApplyResB at HAR
  icases HAR with ⟨%stl', %d4, %Pk4, %hd4, #Hsf, Har, -, -⟩
  have hd4' : d4 = d := srvBkTie_inj d4 d (hd4.1.symm.trans hBT)
  subst d4
  ihave Har : authApplyResB (GF := GF) (.on γa) stl' sa d Pk4 B.E.f B.E.RD B.E.adminGate $$ [Har]
  · rw [← hBam]; iexact Har
  simp only [authApplyResB]
  icases Har with ⟨%hs, %P0, %f0, %T, %be0, Hfu, -, -, Hwh, -, Hpub, Htpa, %Hl, -, -, #Hins, -⟩
  iunfold auth.authOwnFu at Hfu
  icases Hfu with ⟨Hown, -⟩
  imod stop_authOpen B.E C.γr γa hs sa stl' T d B.E.RD hBam hau Hl hrev B.E.adminGate $$ [Hown Hwh Hpub]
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
  ihave Hcr0 := srvStop.census_readers C.s C.E cfg $$ Hcsp
  iunfold srvStopReaders at Hrds
  icases Hrds with ⟨Hrds, HlvR⟩
  rw [hBγ] at *
  ihave Hlv : dghostVar C.E.γlv (DFrac.own 1) false $$ [Hlv HlvR]
  · ihave Hlv : dghostVar C.E.γlv (DFrac.own (1 : Qp).half) false $$ [Hlv]
    · rw [← hBlv]; iexact Hlv
    ihave Hlv := (dghostVar_fractional (GF := GF) C.E.γlv false).fractional (1 : Qp).half (1 : Qp).half |>.2 $$ [Hlv HlvR]
    · iframe Hlv HlvR
    iExactEq Hlv; rw [Qp.half_add_half]
  ihave Hrs := (hRS C.E.γ (srvKeepRdN + 1) srvRevokePoolN).2 $$ [Hcr0 Hrds]
  · iframe Hcr0 Hrds
  ihave Hrs := (hRS C.E.γ (srvKeepRdN + 1 + srvRevokePoolN) 1).2 $$ [Hrs Hrdk]
  · iframe Hrs Hrdk
  rw [srvKeepRdN_total]
  ihave Hwand : iprop(mvcc.api.mvccClosed C.E.γ ∗ mvcc.api.mvccReaders C.E.γ mvcc.api.mvccReaderN ∗
        mvcc.api.mvccBackend C.E.γ srvWindowShare (mvcc.api.etcdStorage d) (B.E.Pk d) ∗ backend.bOpen d.γB backend.rdOpen ={⊤}=∗
      backend.bOpen d.γB 1 ∗ mvcc.api.mvccBackend C.E.γ srvWindowShare (mvcc.api.etcdStorage d) (B.E.Pk d))
    $$ [HoA HoM Hhalf HbPl HoMeta]
  · iintro ⟨Hc, Hr, Hm, HoB⟩
    ihave HbPl := backend.bkRPool_shares _ _ _ $$ [HbPl HoMeta HoB]
    · iframe HbPl HoMeta HoB
    icases HbPl with ⟨-, HoPs⟩
    ihave Hw := stop_census_open hCR C.E.γ d srvWindowShare (B.E.Pk d) $$ [HoA HoM Hhalf HoPs]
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
  -- (D67 lead 25) the stop channels at the installed `Pr` and the hook's certificate `Hk`, with its freeze
  -- certificate: the stop commit's request from it (`commitReq_freezeAt`)
  iunfold srvStopChansM at Hsch
  icases Hsch with ⟨%PrS, %HkC, #HB, #HfzS, #HSC, #HcvS⟩
  iunfold isServerCI at HCI
  icases HCI with ⟨-, #Hci, #Hinv, -⟩
  -- (ledger "Amendment D1 stop path") at the generation's lock and the server's CI predicate (`tmFreezeLaw`)
  ihave #Hreq := hFz C.γr.raft.raft.cl tag hOn hSave hPut hUR hID hName hSafe TRow.triv B.γ C.ci
    d.γB d.P
    (mvcc.api.mvccW d.gx) d.be bh lgh hcK (KBReal_claimHk d) hhP st hp.1.1 (links C.γr k0 C.ρ.lw) PrS HkC qo
    $$ [Hspkg Hbpkg Hschpkg Hcipkg Hbhk HhkAt HB HfzS HcvS Hci Htp Hinv]
  · iframe #
  icases Hkv with ⟨%kv, #Hkva, #HisKV, %HkvE⟩
  -- `s.Cleanup()`, at the crash tag `some i0`
  iapply wp_fupd
  wp_apply hCl C.s lp kv C.E.γ srvWindowShare (B.E.Pk d) stl (auth.tpAdmin stl (.on γa)) C.E.γbe C.E.γlv d
      (DFrac.own (1 : Qp).half.half.half) (mvcc.api.mvccW d.gx)
      (batchLockInv B.γ (TMt C.γr.raft.raft.cl tag B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) PrS HkC (batchLockInv B.γ (TMht C.γr.raft.raft.cl tag B.γ B.γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) iprop(True) v.compactor (applyThreadOpt B.γ qo st) (freezeYOpt B.γ qo st)
      (some i0)
    $$ [Hlst Hop Hrs HmB Hbr Hbe Hg Hlv Hwand Hst Htpa]
    as ⟨-, -, -, -, -, -, %D, -, Hfile⟩
  · iframe Hlpa Hlst Hkva HisKV Hop Hrs HmB Hstla Hacl Htpa Hbr Hbe Hg Hlv HB HSC Hwand Hst Hreq Hcpa Hcpok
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
  iunfold rnWalClosed at Hwc
  icases Hwc with ⟨%st2, #Hst2, Hw⟩
  iunfold rnWalClosedW at Hw
  icases Hw with ⟨%cidw, %Hsw, Hw, ⟨%Hidx, %Hcl, %Hcm, %Hsp⟩, -⟩
  ihave Hw := walFilesAt_walFilesRT _ _ _ _ _ Hidx Hcl Hcm Hsp $$ Hw
  -- the backend path's claim at the stop's data directory
  iunfold srvDataDir at Hdd
  icases Hdd with ⟨#Hdd1, -⟩
  icombine Hdd1 Hdd2 gives %hddeq
  subst hddeq
  imodintro
  iapply HΦ
  simp only [srvStopImgL]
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
  iexists d.γB, i0, D, J, ai
  iframe Hcd HTk
  cases hslot : L.dfSlot with
  | none =>
    isimp only [SrvLent.pathAt, hslot] at Hpath
    iexact Hpath
  | some slot =>
    isimp only [SrvLent.pathAt, hslot] at Hpath
    iexists C.s, C.E.γbe, C.E.γlv; iexact Hpath

end proof

end EtcdGrove
end Perennial
