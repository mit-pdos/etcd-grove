/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).** The WAL's restart
operations over the restart's store (`WalRestart.lean`), from B4-R's lent forms (`RestartWalOpenLent`,
`RestartWalDropLent`) through the store's lens (`walStoreR_lent`):

- `wal.Open.wp_storeR`, `wal.WAL.ReadAll.wp_storeR`, `wal.Repair.wp_storeR`: no abstract change; code's witness
  `walRW … o` (the caller's half of the abstract state, plain) comes back at `o`.
- `wal.WAL.RecordSnapshotDrop.wp_storeR`: the witness comes back at `o.drop` (the abstract state `walAbsDrop o.Hs o.w`).
  The caller's half is a plain witness: the step is determined by the pinned history (no client choice), so no
  `osAUncX` is needed (R1 concerns a half held in the caller's own invariant; the restart's code holds it).
- `walStoreR_handle`: the closed→open step (`bootstrap.walHandleStepK.law`), the store becoming
  `walStore walStoreN γw (walRep h) tok`; the synced mark at `|Hs|` is the closed arm's (walarm step 1).

Defs tier: the callee specs and the law are hypotheses.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The facts the closed rows read at the phase `o`. -/
def walClosedP (o : WalRPh) (d : WalDur) : Prop :=
  ∃ σ : StorContents, walFilesFactsC o.ic.1 o.ic.2 σ (if o.dr then walRestartHist o.Hs else o.Hs) d

/-- **`wal.Open(lg, a.dir, sp)` over the restart's store.** -/
theorem wal.Open.wp_storeR
    (hOp : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.Open.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (lg : Loc) (nm : GoString) (sp : Loc) (s : w64 × w64) (qp : Qp) (o : WalRPh)
    (hia : InArea a.r a.dir nm) (hnm : NameOk nm) (hca : cleanAbsPath a.r) (hpf : PathFits a.dir) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ walSnapIdTerm sp s ∗ WalFs.walUnlockedTok ∗
        walRW γw γk γhw γhw2 o ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Open)) (Val #lg)) (Val #a.dir)) (Val #sp))
    {{ (w : Loc) (err : GoInterface), RET (PairV #w #err);
        Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ∗ walRW γw γk γhw γhw2 o ∗
        ∃ x : Option WalDur, ⌜∃ d : WalDur, x = some d ∧ walClosedP o d⌝ ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.r) 1) ∨
         (⌜err = GoInterface.nil⌝ ∗ ⌜x ≠ none⌝ ∗ WalFs.walOpeningF w a.dir s o.iw ∗
           Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, #Hao, Hpath, Hres, Hcp, #Hsp, Htok, Hw, #Hst⟩ HΦ
  ihave #Hl := walStoreR_lent a X γw γk γhw γhw2 γnm γds tok $$ Hst
  iapply (wal.Open.wp_filesLent hOp walStoreN (walRW γw γk γhw γhw2) (walClosedRowsX a X) (fun _ => iprop(True))
    lg a o.iw (walClosedP o) nm sp s qp o hia hnm hca hpf walStoreN_sub_walAuMask (walClosedRowsX_unl a X o))
    $$ [Hpath Hres Hcp Htok Hw] HΦ
  iframe; iframe #

/-- **`w.ReadAll()` over the restart's store** (the newest pair `s` or a torn incarnation, persistent, as the lent
form's). -/
theorem wal.WAL.ReadAll.wp_storeR
    (hRA : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.spec (GF := GF) walSrvP walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (nm : GoString) (w : Loc) (s : w64 × w64) (qp qc : Qp) (o : WalRPh)
    (hia : InArea a.r a.dir nm) (hca : cleanAbsPath a.r) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ WalFs.walOpeningF w a.dir s o.iw ∗
        □ (⌜∀ d, walClosedP o d → some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut)⌝ ∨
          WalFs.walTornI a.dir o.iw) ∗
        walRW γw γk γhw γhw2 o ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"ReadAll"))
        (Val #()))
    {{ (mdp : GoSlice) (hp : Loc) (sl : GoSlice) (err : GoInterface),
        RET (PairV (PairV (PairV #mdp #hp) #sl) #err);
        Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) qc ∗ walRW γw γk γhw γhw2 o ∗
        ∃ d : WalDur, ⌜walClosedP o d⌝ ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ WalFs.walReadFailedF walSrvMr w a.dir ∗ errIsTerm err) ∨
         (⌜err = GoInterface.nil⌝ ∗ ∃ (σ : StorContents) (esL : List Loc),
          ⌜walReadAllOk (d.H.map WalOpG.toM) d.cut s σ⌝ ∗ walSrvP.hsIn hp σ.hs ∗ sl ↦*□ esL ∗
          walEntsIn walSrvP esL σ.ents ∗ mdp ↦*□ d.metadata ∗
          WalFs.walOpenWFD walSrvP walSrvMr w a.dir o.iw (walPendDrop (d.H.map WalOpG.toM)) ∗
          WalFs.walNamed a.dir o.iw ∗ WalFs.walSyncedLb a.dir o.iw d.H.length ∗ WalFs.walLenLb w a.dir o.iw d.H.length ∗
          WalFs.walPurgeW w a.dir)) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hao, Hpath, Hcp, Hop, #Hs, Hw, #Hst⟩ HΦ
  ihave #Hl := walStoreR_lent a X γw γk γhw γhw2 γnm γds tok $$ Hst
  iapply (wal.WAL.ReadAll.wp_filesLent hRA walStoreN (walRW γw γk γhw γhw2) (walClosedRowsX a X) (fun _ => iprop(True))
    a o.iw (walClosedP o) nm w s qp qc o hia hca walStoreN_sub_walAuMask (walClosedRowsX_unl a X o)
    (fun _ hd => walClosedRows_mono hd)) $$ [Hpath Hcp Hop Hw] HΦ
  iframe; iframe #

/-- **`wal.Repair(lg, a.dir)` over the restart's store.** -/
theorem wal.Repair.wp_storeR
    (hRp : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Repair.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (lg : Loc) (nm : GoString) (qp : Qp) (o : WalRPh)
    (hia : InArea a.r a.dir nm) (hnm : NameOk nm) (hca : cleanAbsPath a.r) (hpf : PathFits a.dir) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
        WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok ∗
        walRW γw γk γhw γhw2 o ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Repair)) (Val #lg)) (Val #a.dir))
    {{ (b : Bool), RET #b; Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ∗
        Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ (WalFs.walUnlockedTok ∨ ⌜b = false⌝) ∗ walRW γw γk γhw γhw2 o ∗
        ⌜∃ d : WalDur, walClosedP o d⌝ }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, #Hao, Hpath, Hres, Hcp, Htok, Hw, #Hst⟩ HΦ
  ihave #Hl := walStoreR_lent a X γw γk γhw γhw2 γnm γds tok $$ Hst
  iapply (wal.Repair.wp_filesLent hRp walStoreN (walRW γw γk γhw γhw2) (walClosedRowsX a X) (fun _ => iprop(True))
    lg a o.iw (walClosedP o) nm qp o hia hnm hca hpf walStoreN_sub_walAuMask (walClosedRowsX_unl a X o))
    $$ [Hpath Hres Hcp Htok Hw] HΦ
  iframe; iframe #

/-- **`w.RecordSnapshotDrop()` over the restart's store**: from the undropped phase `o` (`o.dr = false`), the
witness back at `o.drop` (the abstract state `walAbsDrop o.Hs o.w`) in both outcomes. -/
theorem wal.WAL.RecordSnapshotDrop.wp_storeR
    (hRd : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    [go.BasicIntoValInj] (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok]
    (hX : walDropStable X) (w : Loc) (pd : Option HardStateM) (o : WalRPh) (hpd : pd = walPendDrop o.Hs)
    (hdr : o.dr = false) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.walOpenWFD walSrvP walSrvMr w a.dir o.iw pd ∗
        walRW γw γk γhw γhw2 o ∗ walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"RecordSnapshotDrop")) (Val #()))
    {{ (err : GoInterface), RET #err; walRW γw γk γhw γhw2 o.drop ∗
        ((⌜err = GoInterface.nil⌝ ∗ WalFs.walOpenWFI walSrvP walSrvMr w a.dir o.iw ∗
            ∃ d : WalDur, ⌜walSrvHist d.H = o.Hs⌝ ∗
              (match pd with
               | some _ => WalFs.walSyncedLb a.dir o.iw (d.H.length + 1) ∗ WalFs.walLenLb w a.dir o.iw (d.H.length + 1)
               | none => True)) ∨
          ⌜err ≠ GoInterface.nil⌝) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hao, Hwfd, Hw, #Hst⟩ HΦ
  ihave #Hl := walStoreR_lent a X γw γk γhw γhw2 γnm γds tok $$ Hst
  iapply (wal.WAL.RecordSnapshotDrop.wp_filesLent hRd walStoreN (walRW γw γk γhw γhw2) (walClosedRowsX a X)
    (fun _ => iprop(True)) a o.iw o.Hs w pd o o.drop hpd trivial walStoreN_sub_walAuMask
    (walClosedRowsX_drop a X hX o hdr) (by iintro H; iexact H)) $$ [Hwfd Hw] HΦ
  iframe; iframe #

/-- **The closed→open step** (`bootstrap.walHandleStepK.law`) over the restart's store, after the drop record
(`o.dr = true`): the reopened WAL code holds and the closed rows become the open handle `h` (chosen, `walHdlS`), and
the store is `walStore walStoreN γw (walRep h) tok`, at the same abstract state, so the running server's operations
(n4b's) apply. The reopened WAL's history `walHistH h (walRestartHist o.Hs) true` is returned to the caller (decision
(c): it goes on to the server's `.handle` row and raft's durability invariant, `InvCrashImage.lean`'s
`srvWalRow_filesHandle`), and the store's born arm is the lent one (`walLentAt`, at the mark `m = |o.Hs|`), so the
history is not spent twice. (Ruling (A)) **The hand-off of the area's crash token**: the closed rows hold
`walCrashTok a.W` (`walClosedK`); the step moves it, with the area's invariants `walAreaInv a` (a premise, persistent),
into the run's `srvWalKeep h` in the post; the open arm `walRep h` holds no token, so it is never in both. The synced mark at `|o.Hs|` is the closed arm's (`walClosedK`, walarm step 1).
(S0 reshape R3) The shot (`walHdl_shootQ`) takes code's half (in `walRW`), the closed arm's quarter and the run's keep
slot's quarter `walHdlQ γhw`, a premise. -/
theorem walStoreR_handle (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF)
    (X : WalAbs → IProp GF) [∀ w, Timeless (X w)] (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (o : WalRPh) (md : WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) (w : Loc) (qp : Qp) (E : CoPset)
    (ho : o.w = .made md (c :: H) m) (hdr : o.dr = true) (hE : (↑walStoreN : CoPset) ⊆ E)
    (hdir : a.dir = cfg.DedicatedWALDir') (hrf : ∀ σ, walRead o.Hs = some σ → walReadFacts σ) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗ walRW γw γk γhw γhw2 o ∗
      walHdlQ γhw ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      walAreaInv a ∗
      WalFs.walOpenWFI walSrvP walSrvMr w a.dir o.iw ∗ WalFs.walPurgeW w a.dir ∗
      WalFs.walSyncedLb a.dir o.iw (walRestartHist o.Hs).length ∗
      WalFs.walLenLb w a.dir o.iw (walRestartHist o.Hs).length ∗
      WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗
      Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      ∃ (h : WalH GF) (σ : StorContents), walHdlS γhw h ∗
        ⌜h.toWalA = a ∧ h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2 ∧ walRead o.Hs = some σ ∧
          walOkFrom (walRestartHist o.Hs).length (walRestartHist o.Hs)⌝ ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
        ghostVar γw (1 : Qp).half o.w ∗ walHdlP γhw2 ∗ ghostVar γk (1 : Qp).half (o.iw, o.Hs, o.dr, o.ic) ∗
        walHistH h (walRestartHist o.Hs) true ∗ srvWalKeep h ∗ wal.restartOkL cfg o.ic.1 o.ic.2 w h σ o.Hs ∗
        (Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
          WalFs.walAreaRes a.jr)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro ⟨#Hinv, Hw, Hq, Hnc, #Hai, Hwf, Hpur, #Hsy, Hlen, #Hao, Hcp, Hpath, Hres⟩
  iunfold walRW at Hw
  icases Hw with ⟨Hw, Hk, Hp, Hp2⟩
  unfold walStore
  dsimp only
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases ghostVar_agree γw _ _ _ _ $$ Hw Hw' with %hw
  subst hw
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, Hk', HK, Hp', Hq2⟩ | ⟨%h, Hcur, -, -⟩ | ⟨Hf, -⟩)
  rotate_left
  · iexfalso; unfold walHdlCur
    icases Hcur with (⟨#HS, -⟩ | ⟨%h0, #HS, -⟩)
    · iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
    · iapply walHdl_PS $$ [Hp HS]; iframe Hp HS
  · iexfalso; iapply walFreshK_pins a γk γhw γnm γds _ _ $$ [Hk Hf]; iframe Hk Hf
  icases ghostVar_agree γk _ _ _ _ $$ Hk Hk' with %hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨hiw, hHs, hdr', hic⟩ := hk
  subst hiw hHs hdr' hic
  ihave HK : walClosedK a o.iw o.Hs o.dr o.ic (.made md (c :: H) m) $$ [HK]
  · rw [← ho]; iexact HK
  iunfold walClosedK at HK
  icases HK with ⟨%d, %σ, Hd, #Hn, #Hsy0, Ht, %hf⟩
  rw [hdr] at hf
  simp only [↓reduceIte] at hf
  obtain ⟨hfc, hcut, hpur, hmd, hm, hab⟩ := hf
  have hread : walRead o.Hs = some σ := by rw [← walRead_restartHist]; exact hfc.2.1
  imod hStep cfg a o.ic.1 o.ic.2 o.iw w σ o.Hs qp (E \ ↑walStoreN) hdir (hrf σ hread)
    $$ [Hd Hwf Hpur Hlen Hcp Hpath Hres] with ⟨%h, HH, %hh, Hok, Hrest⟩
  · unfold walFilesK
    iframe Hwf Hpur Hsy Hlen Hao Hcp Hpath Hres
    iexists d
    iframe Hd Hn Hsy0
    ipureintro
    simp only [↓reduceIte]
    exact ⟨hfc, hcut, hpur⟩
  obtain ⟨ha, hinc, hhmd⟩ := hh
  ihave Hkeep := srvWalKeep_of_area h a ha $$ [Hai Ht]
  · iframe Hai Ht
  imod walHdl_shootQ γhw h $$ [Hp Hp' Hq] with #HS
  · iframe Hp Hp' Hq
  have hrep : ⊢ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m -∗ walRepPin h (o.iw, o.Hs, o.dr, o.ic) o.w := by
    rw [ho]
    iintro #Hsy1
    iapply walRepPin_lent h _ md c H m hdr
    unfold walLentAt
    iframe Hsy1
    ipureintro
    exact ⟨hhmd.trans hmd.symm, o.ic.1, o.ic.2, hmd⟩
  ihave #Hsy1 : WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m $$ []
  · subst ha
    rw [hinc, hm]
    iexact Hsy0
  ihave Hrep := hrep $$ Hsy1
  imod Hclose $$ [Hw' Hrep HX Hq2 Hk'] with -
  · inext; ileft; iexists o.w
    iframe Hw' HX
    iunfold walRepR
    iright; ileft
    iexists h
    isplitl [Hq2]
    · iapply walHdlCur_first; iframe HS Hq2
    isplitr
    · ipureintro; exact ha
    iapply walRepK_pin γk γhw2 h o.w _ $$ [Hk' Hrep]
    iframe Hk' Hrep
  imodintro
  iframe Hnc Hw Hp2 Hk
  iexists h, σ
  iframe HS HH Hkeep Hok Hrest
  isplitr
  · ipureintro
    refine ⟨ha, hinc, hhmd.trans hmd.symm, hmd, hread, ?_⟩
    have hok := walOkFrom_restartHist (Hs := o.Hs) (by rw [hfc.2.1]; rfl) hfc.2.2.1 hfc.2.2.2.1 hfc.2.2.2.2.1
    intro j h1 h2
    exact hok j (Nat.le_trans (walRestartHist_length_ge o.Hs) h1) h2
  iexact Hinv

/-- (4(b), H1) **The store at the second one-shot's handle**: once `γhw2` is shot at `h` (after the first at `h0`),
the store's only arm left is the open one at `h`, so the store is `walStore walStoreN γw (walRep h)`. -/
theorem walStoreR_pin2 (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF)
    (h h0 : WalH GF) (ha : h.toWalA = a) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      walHdlS γhw h0 ∗ walHdlS γhw2 h ⊢
      walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok := by
  iintro ⟨#Hinv, #HS0, #HS⟩
  unfold walStore
  dsimp only
  iapply inv_iff walStoreN
    iprop((∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗ (walRepR a γk γhw γhw2 γnm γds w ∗ X w)) ∨ crashed ∗ tok)
    iprop((∃ w : WalAbs, ghostVar γw (1 : Qp).half w ∗ (walRep h w ∗ X w)) ∨ crashed ∗ tok) $$ Hinv []
  inext; imodintro
  isplit
  · iintro (⟨%w1, Hg, Hr, HX1⟩ | Hc)
    · ileft; iexists w1; iframe Hg HX1
      iunfold walRepR at Hr
      icases Hr with (⟨%iw1, %Hs1, %dr1, %ic1, -, -, -, Hq⟩ | ⟨%h1, Hcur, %ha1, Hr⟩ | ⟨-, Hq⟩)
      · iexfalso; iapply walHdl_QS $$ [Hq HS]; iframe Hq HS
      rotate_left
      · iexfalso; iapply walHdl_QS $$ [Hq HS]; iframe Hq HS
      unfold walHdlCur
      icases Hcur with (⟨-, Hq⟩ | ⟨%h2, -, #HS1⟩)
      · iexfalso; iapply walHdl_QS $$ [Hq HS]; iframe Hq HS
      icases walHdl_SS γhw2 h h1 (ha.trans ha1.symm) $$ [HS HS1] with %e
      · iframe HS HS1
      subst e
      iapply walRepK_rep $$ Hr
    · iright; iexact Hc
  · iintro (⟨%w1, Hg, Hr, HX1⟩ | Hc)
    · ileft; iexists w1; iframe Hg HX1
      iunfold walRepR
      iright; ileft; iexists h
      isplitr
      · unfold walHdlCur; iright; iexists h0; iframe HS0 HS
      isplitr
      · ipureintro; exact ha
      iapply walRepK_of_S $$ [Hr]; iframe HS Hr
    · iright; iexact Hc

/-- (4(b), H1) **The restart settles on the first open's handle** (catch-up did not reopen: case (A), or the backend
not ahead): the second one-shot is shot at the first's handle `h` (code's half, the slot's quarter, and the store's
quarter, from the open arm at `h`), so the current handle is pinned for good and the store is at `walRep h`. -/
theorem walStoreR_settle (a : WalA GF) (X : WalAbs → IProp GF) [∀ w, Timeless (X w)]
    (γw γk γhw γhw2 γnm γds : GName) (tok : IProp GF) [Timeless tok] (h : WalH GF) (ha : h.toWalA = a)
    (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      walHdlS γhw h ∗ walHdlP γhw2 ∗ walHdlQ γhw2 ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
      |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHdlS γhw2 h ∗
        walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok := by
  iintro ⟨#Hinv, #HS, Hp2, Hq2, Hnc⟩
  ihave #Hst : walStore (L := hG.goose_localGS) walStoreN γw
    (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok $$ []
  · iexact Hinv
  unfold walStore
  dsimp only
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (⟨%w', Hw', Hrep, HX⟩ | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold walRepR at Hrep
  icases Hrep with (⟨%iw, %Hs, %dr, %ic, -, -, Hq, -⟩ | ⟨%h1, Hcur, %ha1, Hr⟩ | ⟨Hf, -⟩)
  · iexfalso; iapply walHdl_QS $$ [Hq HS]; iframe Hq HS
  rotate_left
  · iexfalso; iapply walFreshK_shot a γk γhw γnm γds _ h $$ [HS Hf]; iframe HS Hf
  unfold walHdlCur
  icases Hcur with (⟨#HS1, Hq2'⟩ | ⟨%h0, -, #HS2⟩)
  rotate_left
  · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
  icases walHdl_SS γhw h h1 (ha.trans ha1.symm) $$ [HS HS1] with %e
  · iframe HS HS1
  subst e
  imod walHdl_shootQ γhw2 h $$ [Hp2 Hq2 Hq2'] with #HS2
  · iframe Hp2 Hq2 Hq2'
  imod Hclose $$ [Hw' Hr HX] with -
  · inext; ileft; iexists w'
    iframe Hw' HX
    iunfold walRepR
    iright; ileft; iexists h
    isplitr
    · unfold walHdlCur; iright; iexists h; iframe HS HS2
    isplitr
    · ipureintro; exact ha
    iapply walRepK_of_S $$ [Hr]
    iframe HS2
    iapply walRepK_rep $$ Hr
  imodintro
  iframe Hnc HS2
  ihave Hres := walStoreR_pin2 a X γw γk γhw γhw2 γnm γds tok h h ha $$ [Hst HS HS2]
  · unfold walStore; dsimp only; iframe Hst HS HS2
  iunfold walStore at Hres
  iexact Hres

end ops

end Robust
end EtcdGrove
end Perennial
