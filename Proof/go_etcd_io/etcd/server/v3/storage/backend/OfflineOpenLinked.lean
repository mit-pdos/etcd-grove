/- Offline restore alternates between database and WAL operations sharing
one call key. Give back the exact permission used for bbolt.Open, while
the backend retains the inode and the caller retains the name. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.OfflineFile

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

omit [GoGlobalContext] [go.Semantics] [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [FsSemOk] in
/-- Open either found this file or created it at the claimed name. -/
private theorem openedName (j : Ino) (b : GoString) (h : NamesH)
    (oc : Option (Nat × Nat × Ino)) (i : Ino) (hi : crIno b h oc i) :
    crOut (GF := GF) j (.only [b]) b h (DFrac.own 1) oc ⊢
      ∃ h' : NamesH, osNames j (.only [b]) (DFrac.own 1) h' ∗ ⌜h'.cur !! b = some (.file i)⌝ := by
  rcases oc with _ | ⟨x, s, i0⟩
  · simp only [crOut]
    iintro H
    iexists h
    iframe H
    ipureintro; exact hi
  · simp only [crOut]
    iintro ⟨-, -, H⟩
    iexists _
    iframe H
    ipureintro
    simp only [crIno] at hi
    subst hi
    simp only [NamesH.log]
    exact GMap.lookup_insert _ _ _

variable [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

open go_etcd_io.bbolt in
/-- The plain constructor's Open rule. Keep the shared directory key
and its permission fraction fixed across the call. -/
private theorem openOffline (path : GoString) (u : Bool) (D : backend.Data)
    (R : Roots) (parent : GoString) (qc : Qp) (hne : FsNoErr) :
  ∀ (mode : w32) (opts : Loc) (dq : DFrac) (o : backend.OptsM), mode &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗
      (restore.loanFile R parent path D ∗ osCallPerm (callKey R parent) qc) ∗
      backend.optsAtS opts dq o u u ∗ ⌜o.ok ∧ o.noErr⌝ ∗
      (⌜o.logger = GoInterface.nil⌝ ∨ backend.boltLogger o.logger) }}
    (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #path)) (Val #mode)) (Val #opts))
  {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
      (∃ x : w64, ⌜sint.Z x ≤ 0xFFFFFFFFFFFF⌝ ∗ backend.optsAtSy opts dq { o with initialMmapSize := x } (!u)) ∗
      ⌜err = GoInterface.nil⌝ ∗ ∃ (γv : VDB) (γ : DBNames) (_ : Ino), ownDBN db γv γ D ∗
        (dbHalf γv D ∗ ∃ i : Ino, inoCur γv (1 : Qp).half.half i) ∗
        genCurAt γv (1 : Qp).half.half db ∗ onFs (bbolt.boltCloserQ γ (1 : Qp).half) ∗
        wrTok γ ∗ isDB db γ ∗ dbFile db γv path ∗
        (restore.loanBPath R parent γv path ∗ osCallPerm (callKey R parent) qc) }} := by
  intro mode opts dq o hpm
  obtain ⟨Sio, hino, hio, hlock, hpath⟩ := id hne
  letI : FsNoErrAll := ⟨Sio, hino, hpath, hio, hlock⟩
  simp only [backend.isDB, backend.boltLogger, theFs_eq, onFs_eq]
  iintro %Φ ⟨#Hpkg, ⟨Hf, Hcp⟩, Hbo, %Hok, #Hlog⟩ HΦ
  iunfold restore.loanFile at Hf
  icases Hf with ⟨%d, %b, %dqp, %j, %hn, %hpb, #Hinv, #Hsi, Hpath, Hnm, Hnh⟩
  obtain ⟨hp, hb, hfit, hkey⟩ := hpb
  subst path
  rw [← hkey]
  icases optsAtS_boltS opts dq o u Hok.1 Hok.2 $$ Hbo with ⟨%f, %Hok', Hbo, Hback⟩
  ihave #Hlog' : ⌜(o.toBolt false f).logger = GoInterface.nil⌝ ∨
      bbolt.boltLogger (o.toBolt false f).logger $$ []
  · icases Hlog with (%Hl | #Hl)
    · ileft; ipureintro; exact Hl
    · iright
      rw [show (o.toBolt false f).logger = o.logger from rfl]
      iexact Hl
  have hopen := bbolt.wp_Open (GF := GF) (hG := hG) (.caller (!u)) (dbNs (child d b)) 0
    R d b dqp j qc hn mode opts dq (o.toBolt false f) D hb hpm trivial
  dsimp only [bbolt.openHold, bbolt.openOpts, bbolt.openOut, bbolt.openGot, bbolt.openFits] at hopen
  icases bbolt.nameHolds_notDir hn b D $$ Hnh with ⟨Hnh, %hnd⟩
  ihave Hnh : (bbolt.nameHolds hn b D ∨ ⌜∃ J, hn.cur !! b = some (.dir J)⌝ ∨ ⌜¬ PathFits (child d b)⌝) $$ [Hnh]
  · ileft; iexact Hnh
  iapply wp_fupd
  wp_apply hopen $$ [$Hpkg $Hinv $Hsi $Hpath $Hcp $Hnm $Hnh $Hbo $Hlog']
    as %db %err ⟨Hbo, Hpath, Hcp, %oc, Hcr, Hres⟩
  · iframe %Hok'
    ipureintro; exact dbNs_osN _
  icases Hres with (⟨%He, %γ, %i, %hnc, #Hdb, #Hino, ⟨Hst, Hcl, Hwr, -⟩⟩ | %Hbad)
  rotate_left
  · exact (Hbad.2 hnd).elim (absurd hne) (absurd hfit)
  obtain ⟨hns, hl0, hci, -, hpth⟩ := hnc
  icases openedName j b hn oc i hci $$ Hcr with ⟨%hn', Hnm, %hh'⟩
  ihave Hbo := Hback $$ Hbo
  icases (backend.boltState_halves γ D).1 $$ Hst with ⟨Hst, Hsh⟩
  imod vdb_alloc db γ D i (by rw [hpth]; exact hns) $$ [Hdb Hst Hino Hcl]
    with ⟨%γv, %gd, %hv, Hown, Hc2, Hgq, Hi2, Hi4, #Ha, Hclh⟩
  · iframe Hdb Hst Hino Hcl
    ipureintro; exact hl0
  obtain ⟨hv1, -, hv3, -, -⟩ := hv
  imodintro
  iapply HΦ
  iframe Hbo
  isplitr
  · ipureintro; exact He
  iexists γv, γ, i
  iframe Hown Hgq Hclh Hdb Hcp
  isplitl [Hc2 Hsh Hi4]
  · isplitl [Hc2 Hsh]
    · unfold dbHalf dbHalfN
      iexists γ, gd
      iframe Hc2
      isplitr
      · ipureintro; exact ⟨hv3, hv1.symm⟩
      rw [onFs_eq]; iexact Hsh
    iexists i; iexact Hi4
  unfold wrTok dbFile
  isplitl [Hwr]
  · rw [onFs_eq]; iexact Hwr
  isplitr
  · ipureintro; rw [hv1]; exact hns
  iunfold restore.loanBPath
  iexists i, d, b, dqp, j, hn'
  iframe Hi2 Hinv Hsi Hpath Hnm
  ipureintro; exact ⟨rfl, hb, hh', hfit, hkey⟩

/-- Open a plain backend and leave the shared permission available for
the following WAL creation. -/
theorem backend.newBackend.wp_offline (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (R : Roots) (parent : GoString)
    (qc : Qp) (hne : FsNoErr) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      (restore.loanFile R parent cfg.Path' D ∗ osCallPerm (callKey R parent) qc) ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗ threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r;
      (∃ (b : Loc) (γ : BNames),
        ⌜r = #b⌝ ∗ newPostK γ P W Pk K b D ∗ hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗
          (restore.loanBPath R parent γ.db cfg.Path' ∗ osCallPerm (callKey R parent) qc) ∗ threadTok) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }} := by
  iintro %Φ ⟨Hpk, Hzl, Hf, Hc, Hh, Hv, Hmk, Ht⟩ HΦ
  have hcore := (backend.newBackend.wp_proofCore wp_newBoltLoggerZap BackendConfig.wp_mmapSize
    zap.wp_NewNop zap.wp_String zap.wp_Error zap.Logger.wp_Panic wp_newBatchTxBuffered backend.wp_run
    cfg P D W Pk K .plain
    iprop(restore.loanFile R parent cfg.Path' D ∗ osCallPerm (callKey R parent) qc)
    (fun _ γd => iprop(restore.loanBPath R parent γd cfg.Path' ∗ osCallPerm (callKey R parent) qc))
    (fun _ γd => iprop(dbHalf γd D ∗ ∃ i : Fs.Ino, inoCur γd (1 : Qp).half.half i))
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    (openOffline cfg.Path' cfg.UnsafeNoFsync' D R parent qc hne)
    (fun _ γ _ gd _ => by
      simp only [BModeF.at, dmFresh]
      iintro ⟨⟨Hh, %i, Hq⟩, Hf, -, -, -, Hown⟩
      iapply cmt_alloc_plain γ P (W γ) (Pk γ) D gd i (fun _ => iprop(True)) (fun _ => iprop(True))
      iframe Hh Hf Hown Hq) (fun _ h => by simp [BModeF.at, BMode.tagOf] at h))
  simp only [BModeF.at, BMode.tagOf] at hcore
  iapply hcore $$ [Hpk Hzl Hf Hc Hh Hv Hmk Ht]
  · iframe Hpk Hzl Hf Hc Hh Hv Ht
    iapply fresh_R P D W Pk K (fun (_ : Fs.Ino) => (.plain : BMode HasLC.hasLC GF))
    iapply fresh_hkc P D W Pk K (fun (_ : Fs.Ino) γ => kbIcM P W Pk (.plain : BMode HasLC.hasLC GF) γ)
    iintro %i0 %γ Hin
    imod Hmk $$ %γ Hin with ⟨HW, HPk, HK⟩
    imodintro
    iframe HW HPk HK
    simp only [kbIcM]
    itrivial
  inext
  iintro %r Hr
  iapply HΦ
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hp, Hh, Hbf, Ht, -, Hbp⟩ | Hbad)
  · ileft
    iexists b, γ
    iframe Hh Hbf Hbp Ht
    isplitr
    · ipureintro; exact Hr
    rw [newPostK_eq]
    iapply newPostKMIn_to_KM γ P W Pk K b D none (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    iexact Hp
  · iright; iexact Hbad

end Perennial.EtcdGrove
