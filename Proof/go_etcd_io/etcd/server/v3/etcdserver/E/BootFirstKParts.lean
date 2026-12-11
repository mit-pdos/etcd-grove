/-
(hNS H7, R7, 2026-12-09) **The crash-mode first start's segments** (`notes/n3/h7-composition-plan.md` §4 R7): one
helper triple per segment of `bootstrap`'s first start in crash mode, over the callees' specs, for
`bootstrap.wp_proofFirstK`.

- **Step 12** (`bootstrap.go:128`: `bootstrapStorage` → `bootstrapNewWAL` → `wal.Create`): `bootstrapStorage.spec_freshK`
  at `wal.Create.specSrv`'s client of the WAL lend (`Q1`: code's halves of the lend at the fresh WAL) and of the keep
  slot (`Q2 := srvCreateEndQ`, `srvKeepFirst_createEnd`): `bootFirstK_createUs`, `bootFirstK_step12`.
- **Step 13** (`:130`: `Finalize`): `bootstrappedCluster.Finalize.spec` at the open's tag (`bootFirstK_step13`).
- **Step 15** (`:151-157`, the return): the post's witness and `bootOkK`'s crash-mode `Hwal` out of step 12's post
  (`bootFirstK_step15_wal`); `HrDirs` is `dataHalfK_intro` (item 10, `DataHalves.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepCreateEnd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DataHalves
public import GooseLang.Ext.Fs.TreeSharedRoots

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section parts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Step 12's `Q1`: code's halves of the WAL lend at the fresh WAL (`walLent_createAU`'s commit). -/
def bootFirstKQ1 (γl γs : GName) (md : List w8) (i : Nat) : IProp GF :=
  iprop(dghostVar γl (DFrac.own (1 : Qp).half) () ∗ ghostVar γs (1 : Qp).half (i, some (walDurFresh md)))

/-- **Step 12's client updates** (`wal.createUs`): the rename from the WAL lend (`walLent_createAU`, at the state `o`
`Exist`'s `false` allows), `Create`'s end in the keep slot (`srvKeepFirst_createEnd`). -/
theorem bootFirstK_createUs (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (a : WalA GF) (hka : kp.h.toWalA = a)
    (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k) (hL : WalH GF) (hLa : hL.toWalA = a) (cid : w64)
    (i0 : Ino) (γb : backend.DBNames) (γl γs : GName) (i : Nat) (o : Option WalDur) (ho : wal.ExistFalseOk o) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      srvRehandleKbLaw Kb -∗
      srvKeepPh γph (1 : Qp).half (.first false false true) -∗
      ghostVar kp.γw (1 : Qp).half (WalRowSt.lent γl) -∗ dghostVar γl (DFrac.own (1 : Qp).half) () -∗
      ghostVar γs (1 : Qp).half (i, o) -∗
      inv walLentN (walLentI hL γl γs) -∗ dghostVar kp.γk DFrac.discard (some i0) -∗
      wal.createUs a id cid (bootFirstKQ1 γl γs (walMetaEnc id cid)) (srvCreateEndQ γ id dd γph kr kp i0 γb) := by
  obtain ⟨aL, injL, wL, γL, mdL, γhL⟩ := hL
  simp only at hLa
  subst hLa
  iintro #Hinv #HO2 Hph Hw Ht Hs #Hlinv #Hkc
  iunfold wal.createUs
  isplitl [Ht Hs]
  · unfold bootFirstKQ1
    letI := aL.ext; letI := aL.semOk; letI := aL.has
    iapply (walCreateX_of_au (W := aL.W))
    iapply (walLent_createAU ⟨aL, injL, wL, γL, mdL, γhL⟩ γl γs i o (walMetaEnc id cid) ho ⟨id, cid, rfl⟩)
      $$ Hlinv Ht Hs
  · iintro %i' %h %hh HQ Hnc
    obtain ⟨ha', hinc, hmd⟩ := hh
    unfold bootFirstKQ1
    icases HQ with ⟨Ht, Hs⟩
    iapply (srvKeepFirst_createEnd γ id dd γd Kb Kbc kr γph γt kp aL hka hkr ⟨aL, injL, wL, γL, mdL, γhL⟩ h rfl
      ha' cid i' hinc hmd i0 γb γl γs) $$ Hinv HO2 Hph Hw Ht Hs Hlinv Hkc Hnc

/-- **Step 12** (`bootstrap.go:128`): `bootstrapStorage(cfg, be, nil, cl)` in crash mode, the WAL row lent at `γl` (the
lend at `e = false`, §2.3), the slot at `.first false false true`: the storage record, the WAL opened and `Create`'s
end done in the slot (`srvCreateEndQ`: the witness at the opened WAL, `γc` shot, the phase half). -/
theorem bootFirstK_step12 (hStor : bootstrapStorage.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl c : Loc) (bc : bootstrappedCluster) (dq dqc : DFrac)
    (cid : w64) (Hnf : cfg.UnsafeNoFsync' = false)
    (γ : SrvRaft) (id : w64) (hid : bc.nodeID' = id) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF) (a : WalA GF) (hka : kp.h.toWalA = a)
    (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k) (hL : WalH GF) (hLa : hL.toWalA = a)
    (i0 : Ino) (γb : backend.DBNames) (γl γs : GName) (i : Nat) (o : Option WalDur) (ho : wal.ExistFalseOk o) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ bootFs.walPartK cfg a ∗ c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvRehandleKbLaw Kb ∗ srvKeepPh γph (1 : Qp).half (.first false false true) ∗
        ghostVar kp.γw (1 : Qp).half (WalRowSt.lent γl) ∗ dghostVar γl (DFrac.own (1 : Qp).half) () ∗
        ghostVar γs (1 : Qp).half (i, o) ∗ inv walLentN (walLentI hL γl γs) ∗
        dghostVar kp.γk DFrac.discard (some i0) }}
      (App (App (App (App (Val (@! bootstrapStorage)) (Val #cfg)) (Val #bkl)) (Val #(null : Loc))) (Val #c))
    {{ (s : Loc), RET #s;
        ∃ (sto : bootstrappedStorage) (bw : bootstrappedWAL), s ↦ sto ∗ sto.wal' ↦ bw ∗
          ⌜sto.backend' = bkl ∧ bw.lg' = cfg.Logger' ∧ bw.haveWAL' = false ∧ bw.st' = null ∧
            bw.ents' = slice.nil ∧ bw.snapshot' = null ∧ bw.meta' = null⌝ ∗
          wal.bootOkQ cfg id cid bw.w' a (srvCreateEndQ γ id dd γph kr kp i0 γb) ∗
          c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid }} := by
  subst hid
  iintro %Φ ⟨#Hpkg, #Hzlg, Hwp, Hc, Hcid, #Hinv, #HO2, Hph, Hw, Ht, Hs, #Hlinv, #Hkc⟩ HΦ
  ihave Hus := bootFirstK_createUs γ bc.nodeID' dd γd Kb Kbc kr γph γt kp a hka hkr hL hLa cid i0 γb γl γs i o ho
    $$ Hinv HO2 Hph Hw Ht Hs Hlinv Hkc
  iapply (bootstrapStorage.spec_freshK hStor cfg bkl c bc dq dqc cid a _ _ Hnf) $$ [Hwp Hus Hc Hcid]
  · iframe Hpkg Hzlg Hwp Hus Hc Hcid
  iexact HΦ

/-- **Step 13** (`bootstrap.go:130`): `Finalize` on a first start (`bw.haveWAL' = false`) at the crash-mode open's tag
`some i0` (`bootstrappedCluster.Finalize.spec` at `tg`, f284b763dd): its post with the claim tokens folded back into the
constructor's post at the tag (`bootNewPostIn_newPostK`), as `bootOkK`'s `Hnew` at `t = some i0` takes it. -/
theorem bootFirstK_step13 (hFin : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF) (N : Nat)
    (D : backend.Data) (dq dqs dqb dqw : DFrac) (i0 : Fs.Ino)
    (hmem : bootGo.membersOk cfg U) (hmap : bootGo.initMapOk U cfg.InitialClusterToken')
    (hid : bc.nodeID' = bootGo.id cfg U) (hhw : bw.haveWAL' = false)
    (hbe : bk.be' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI) (hcl : d.P.has mvcc.clusterBI) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
        sto.wal' ↦{dqw} bw ∗ clusterBuilt bc.cl' U cfg ∗
        backend.newPostKM d.γB d.P W Pk (bootLeft N) d.be D (some i0) ∗ backend.wbTok d.γB }}
      (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
        (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err;
        c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
        backend.newPostKM d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D) (some i0) ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDone U cfg bc.cl' d.be) }} := by
  have h' := hFin false cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw (bootGo.id cfg U) (W64 0) ∅ (fun _ => none) (some i0)
    (fun h => nomatch h)
    (fun _ => ⟨hmem, hmap, hid⟩) (fun h => by rw [hhw] at h; cases h) hbe hm hmr hcl
  simp only [hhw, Bool.false_eq_true, ↓reduceIte] at h'
  iintro %Φ Hpre HΦ
  iapply h' $$ Hpre
  iintro !> %err ⟨Hc, Hs, Hbk, Hbw, Hnew, HtM, Hr⟩
  iapply HΦ
  ihave Hnew := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ $$ [Hnew HtM]
  · iframe Hnew HtM
  iframe

/-- **Step 15's WAL part** (`bootstrap.go:151-157`): step 12's opened WAL with `Create`'s end done in the slot gives the
post's witness `k` at the opened WAL `h` (`srvKPayEq`, `srvKNOk`, the key, the open's inode `i0`, the backend names
`γb`), `bootOkK`'s crash-mode `Hwal` body at `hw := some h`, `γc`'s shot at the witness's open key, and the phase
half. -/
theorem bootFirstK_step15_wal (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id cid : w64)
    (w : Loc) (dd : GoString) (γph : GName) (kr : SrvKeepKey GF) (kp : SrvKN GF) (a : WalA GF) (i0 : Ino)
    (γb : backend.DBNames) :
    wal.bootOkQ cfg id cid w a (srvCreateEndQ γ id dd γph kr kp i0 γb) ⊢
      ∃ (k : SrvKN GF) (h : WalH GF),
        ⌜srvKPayEq k kp ∧ k.h = h ∧ srvKNOk γ id dd k ∧ kr (.first false false true) k ∧ k.i0 = i0 ∧ k.γb = γb⌝ ∗
        (∃ h' : WalH GF, ⌜some h = none ∨ some h = some h'⌝ ∗ wal.bootOkL cfg id cid w h' ∗
          (∃ qp, walAreaHeld h'.toWalA qp)) ∗
        dghostVar kp.γc DFrac.discard (some (srvOpenKey k)) ∗
        srvKeepPh γph (1 : Qp).half (.first false false true) := by
  iintro Hq
  iunfold wal.bootOkQ at Hq
  icases Hq with ⟨%h, %Hha, Hok, Hheld, HQ⟩
  iunfold srvCreateEndQ at HQ
  icases HQ with ⟨%k, %hk, Hshot, Hph⟩
  obtain ⟨hpay, hkh, hok, hkr, hi0, hγb⟩ := hk
  iexists k, h
  iframe Hshot Hph
  isplitr
  · ipureintro; exact ⟨hpay, hkh, hok, hkr, hi0, hγb⟩
  iexists h
  iframe Hok
  isplitr
  · ipureintro; exact Or.inr rfl
  iexists 1
  rw [Hha]
  iexact Hheld

/-- (hNS H7, N4 T4 rev. 3, 2026-12-09) **`dataAreaLeftK` at the WAL area's roots and instances**: the data
directory's leftovers (`BootLeftS.lean`'s `dataAreaLeftK`, whose instances and roots are its own) at `a`'s. -/
def dataAreaLeftKA (a : WalA GF) (d : GoString) (blank : Bool) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  iprop(∃ (j : Fs.Ino) (h : Fs.NamesH), ⌜cleanAbsPath d ∧ d.length < 4096⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) j ∗
    Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames j (.except []) (DFrac.own (1 : Qp).half) h ∗ dataLeftK h blank)

/-- (hNS H7, N4 T4 rev. 3, 2026-12-09; `srvKeepFirst_flipE`'s path input) **The data directory's leftovers at the WAL
area's roots**, at the step of any expression that is not a value: `dataAreaLeftK`'s instances are the program's
(`HasExt.sem_eq`, as are `a`'s) and its roots `a.R`'s (`Fs.wp_osSharedAgree`, against the area's `osSharedInv a.R`,
`walAreaOk`'s in each arm of `wal.bootResLeftKA`). -/
theorem wp_dataAreaLeftK_atArea (a : WalA GF) (d : GoString) (blank : Bool) (e : Expr) (he : toVal e = none)
    (s : Stuckness) (E : CoPset) (hE : ↑Fs.osShN ⊆ E) (Φ : val → IProp GF) :
    ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; Fs.osSharedInv a.R) -∗ dataAreaLeftK d blank -∗
      (dataAreaLeftKA a d blank -∗ WP e @ s; E {{ Φ }}) -∗ WP e @ s; E {{ Φ }} := by
  have hamb := (‹HasExt fsExt›).sem_eq
  obtain ⟨ext, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  have hS := hamb.symm.trans has.sem_eq
  subst hS
  iintro #Hsh Hd HΦ
  iunfold dataAreaLeftK at Hd
  icases Hd with ⟨%S, %ok, %has', %R', %j, %h, %hp, Hd⟩
  have hS' := hamb.symm.trans has'.sem_eq
  subst hS'
  icases Hd with ⟨Hi, #Hsh', Ha, Hp, Hc, Hn, Hl⟩
  iapply Fs.wp_osSharedAgree (L := hG.goose_localGS) R R' e he hE Φ $$ Hsh Hsh'
  iintro %hR
  subst hR
  iapply HΦ
  iunfold dataAreaLeftKA
  iexists j, h
  iframe Hi Hsh Ha Hp Hc Hn Hl
  ipureintro; exact hp

end parts

end EtcdGrove
end Perennial
