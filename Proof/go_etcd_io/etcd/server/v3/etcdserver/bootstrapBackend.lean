/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackend.lean`: `bootstrapBackend(cfg, haveWAL)`
(`bootstrap.go:259-309` at the etcd pin `edc800c6f`), over its callees' specs, by cases on `haveWAL`: the first
start (claim #34, stage 4, 2026-11-23, `notes/bootstrap-proof-plan.md` §7.3-7.4) and the restart (bootstrap
restart S4-A, 2026-12-02, `notes/bootstrap-restart-s4a.md`, "The canonical `bootstrapBackend`": the load's supply
from `boot_mint`, `recoverSnapshot` with the held resource `Rh`, the deferred `Close` on the error paths with the
open token gathered whole). (fsdir, 2026-12-09) Both arms join the fork's new `if !beExist { syncBackendDir(cfg) }`
(`wp_syncBackendDir_out`, `notes/bootstrap-proof-plan.md` §7.11). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistLaws
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.NewConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendHooks
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.CreateMetaBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.Validate
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir
public import Proof.os.SharedExt
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir

@[expose] public section

set_option linter.unusedSectionVars false
-- (perf, 2026-12-16) the unused-variables linter walked this file's long proofs for seconds on the build's critical path
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! ### `wp_proofRestartAtM`'s helpers (B4-R R4, 2026-12-06) -/

/-- The open's output after the stop `Qc ⇒ Qs` (the crash mode's frame; plain mode has none). (hNS H7, N4 (k)) At the
kept file's inode `i0`, the frame constant in the outcome. -/
theorem openOutM_stop {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qc Qs : IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    ⊢ □ (Qc -∗ |NC={⊤}=> Qs) -∗ storage.openOutM path γ P W Pk nf (fun _ => Qc) i0 md Pr Hk -∗
      |NC={⊤}=> storage.openOutM path γ P W Pk nf (fun _ => Qs) i0 md Pr Hk := by
  cases md with
  | plain =>
    simp only [storage.openOutM]
    iintro - H Hnc
    imodintro
    iframe
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM]
    iintro #Hs ⟨Hi, ⟨%oc, HQ⟩, Hf⟩ Hnc
    imod Hs $$ HQ Hnc with ⟨Hnc, HQ⟩
    imodintro
    iframe Hnc Hi Hf
    iexists oc
    iexact HQ

/-- The open's output at other names' functions that agree at its names. -/
theorem openOutM_congr {path : GoString} {γ γ' : BNames} {P P' : BParams} {W W' Pk Pk' : BNames → IProp GF}
    {nf : Bool} {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    (hγ : γ = γ') (hP : P = P') (hW : W γ = W' γ') (hPk : Pk γ = Pk' γ') :
    ⊢ storage.openOutM path γ P W Pk nf Qo i0 md -∗ storage.openOutM path γ' P' W' Pk' nf Qo i0 md := by
  subst hγ hP
  cases md with
  | plain =>
    simp only [storage.openOutM]
    iintro H
    iexact H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM]
    rw [hW, hPk]
    iintro H
    iexact H

/-- (T3-open lead 4) `openOutM_congr` at other lock resources and certificates that agree at its names. -/
theorem openOutM_congrR {path : GoString} {γ γ' : BNames} {P P' : BParams} {W W' Pk Pk' : BNames → IProp GF}
    {nf : Bool} {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr Pr' : BNames → GMap GoString BktData → IProp GF} {Hk Hk' : BNames → Data → IProp GF}
    (hγ : γ = γ') (hP : P = P') (hW : W γ = W' γ') (hPk : Pk γ = Pk' γ')
    (hPr : Pr γ = Pr' γ') (hHk : Hk γ = Hk' γ') :
    ⊢ storage.openOutM path γ P W Pk nf Qo i0 md Pr Hk -∗ storage.openOutM path γ' P' W' Pk' nf Qo i0 md Pr' Hk' := by
  subst hγ hP
  cases md with
  | plain =>
    simp only [storage.openOutM]
    iintro H
    iexact H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM]
    rw [hW, hPk, hPr, hHk]
    iintro H
    iexact H

/-- (hNS H7, N4 (k)) **The open's output pinned to the kept file's inode**: an output whose frame says the outcome's
inode is `i0` is one at `i0` (the plain mode's tag is `none` at every inode), the frame constant. -/
theorem openOutM_pin {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Q : IProp GF} {i i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    ⊢ storage.openOutM path γ P W Pk nf (fun x => iprop(⌜x.2 = i0⌝ ∗ Q)) i md Pr Hk -∗
      ⌜(md.at i).tagOf = (md.at i0).tagOf⌝ ∗ storage.openOutM path γ P W Pk nf (fun _ => Q) i0 md Pr Hk := by
  cases md with
  | plain =>
    simp only [storage.openOutM, BModeF.at, BMode.tagOf]
    iintro H
    iframe H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM]
    iintro ⟨Hi, ⟨%oc, %h, HQ⟩, Hf⟩
    subst h
    isplitr
    · ipureintro; rfl
    iframe Hi Hf
    iexists oc
    iexact HQ

/-- The first open's output at `Qx` (the stopped frame `Qs` on the recovery branch `rec`, `Qc0` else). -/
theorem openOutM_toQx {r : Prop} {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF}
    {nf : Bool} {Qx Qs Qc0 : IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} (h1 : r → Qx = Qs)
    (h2 : ¬ r → Qx = Qc0) :
    ⊢ □ (Qc0 -∗ |NC={⊤}=> Qs) -∗ storage.openOutM path γ P W Pk nf (fun _ => Qc0) i0 md Pr Hk -∗
      |NC={⊤}=> storage.openOutM path γ P W Pk nf (fun _ => Qx) i0 md Pr Hk := by
  by_cases h : r
  · rw [h1 h]; exact openOutM_stop
  · rw [h2 h]
    iintro - H Hnc
    imodintro
    iframe

/-- The first open's output at `Qs` from its output at `Qx` (the stop run on the kept branch). -/
theorem openOutM_toQs {r : Prop} {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF}
    {nf : Bool} {Qx Qs Qc0 : IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} (h1 : r → Qx = Qs)
    (h2 : ¬ r → Qx = Qc0) :
    ⊢ □ (Qc0 -∗ |NC={⊤}=> Qs) -∗ storage.openOutM path γ P W Pk nf (fun _ => Qx) i0 md Pr Hk -∗
      |NC={⊤}=> storage.openOutM path γ P W Pk nf (fun _ => Qs) i0 md Pr Hk := by
  by_cases h : r
  · rw [h1 h]
    iintro - H Hnc
    imodintro
    iframe
  · rw [h2 h]; exact openOutM_stop

/-- (R14) **The open's output lends its frame** (`openFrameM md Qc`: `True` in plain mode, `Qc` in crash mode) and
takes it back. -/
theorem openOutM_frame {path : GoString} {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qc : IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    ⊢ storage.openOutM path γ P W Pk nf (fun _ => Qc) i0 md Pr Hk -∗
      openFrameM md Qc ∗ (openFrameM md Qc -∗ storage.openOutM path γ P W Pk nf (fun _ => Qc) i0 md Pr Hk) := by
  cases md with
  | plain =>
    simp only [storage.openOutM, openFrameM]
    iintro H
    isplitr
    · itrivial
    iintro -
    iexact H
  | crash KB IC Out gic gout γt gq h1 h2 =>
    simp only [storage.openOutM, openFrameM]
    iintro ⟨Hi, ⟨%oc, HQ⟩, Hf⟩
    iframe HQ
    iintro HQ
    iframe Hi Hf
    iexists oc
    iexact HQ

open Fs in
/-- (fsdir, 2026-12-09) **`syncBackendDir(cfg)` over the open's output** (`bootstrapBackend`'s `if !beExist`, the fork's
ffcd2bf): the backend file's directory is the snapshot directory (`snap.backendPath_dir`), whose spine and call
permission the output holds in either mode (plain: `bPath`'s `nameAtF`; crash: `nameDirF`), lent to the sync and given
back; `theFs`'s `FsNoErrAll` gives `FsNoErrOn`, the name's `PathFits` the directory's. The commit bound is taken at
`osLogLb 0` and dropped (the restart arms'); the first start exports it through the caller's sync law
(`wp_syncBackendDir_outL`, #92 item 8). -/
theorem wp_syncBackendDir_out (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }} := by
  iintro %Φ ⟨#Hpkg, Hout⟩ HΦ
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · cases md with
    | plain =>
      isimp only [storage.openOutM, backend.bPath, onFs_none hfs] at Hout
      icases Hout with ⟨Hf, -⟩
      iexfalso; iexact Hf
    | crash KB IC Out gic gout γt gq hc1 hc2 =>
      isimp only [storage.openOutM, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩
      iexfalso; iexact Hf
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
  have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
  imod osLogLb_0 with #Hlb
  cases md with
  | plain =>
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF] at Hout
    icases Hout with ⟨⟨%i, Hbi, %R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hopt⟩
    obtain ⟨hpath, hb, hi, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath
    subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF]
    iframe Hopt
    iexists i
    iframe Hbi
    iexists R, config.snapDirOf cfg.DataDir', b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hn
    ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, Hqo, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath
    subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF]
    iframe Hck Hqo Hino
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp
    ipureintro; exact ⟨hpath, hb, hfit⟩

open Fs in
/-- (#92 item 8, 2026-12-10) **`syncBackendDir(cfg)` over the open's output, the bound exported through the caller's
sync law** (`bootSyncLaw`): as `wp_syncBackendDir_out`, but in crash mode the open's frame `Qo (oc, i0)` gives the
law's lower bound `n` of the log, the sync commits it (`syncBackendDir.spec`'s `osCommitLb n`), and the law's wand
makes the synced frame `Qs (oc, i0)`. Plain mode: the law is `emp` and the output keeps no frame. -/
theorem wp_syncBackendDir_outL (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qo Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk ∗ bootSyncLaw md Qo Qs }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qs i0 md Pr Hk }} := by
  cases md with
  | plain =>
    iintro %Φ ⟨#Hpkg, Hout, -⟩ HΦ
    wp_apply (wp_syncBackendDir_out hSBD cfg hdd (Qo := Qo)) $$ [$Hpkg $Hout] as Hout
    iapply HΦ
    simp only [storage.openOutM]
    iexact Hout
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    iintro %Φ ⟨#Hpkg, Hout, Hlaw⟩ HΦ
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · isimp only [storage.openOutM, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩
      iexfalso; iexact Hf
    obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
    isimp only [bootSyncLaw, hfs] at Hlaw
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, ⟨%oc, Hqo⟩, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    imod Hlaw $$ Hqo with ⟨%n, #Hlb, Hw⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath
    subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc n hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, #Hcm⟩
    iapply HΦ
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF]
    iframe Hck Hino
    isplitl [Hw]
    · iexists oc
      iapply Hw $$ Hcm
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp
    ipureintro; exact ⟨hpath, hb, hfit⟩

instance bootIcLaw_persistent (cl : Cluster) (P : BParams) (md : BMode HasLC.hasLC GF)
    (Q : BNames → w64 → IProp GF) :
    Persistent (bootIcLaw (GF := GF) cl P md Q) := by
  unfold bootIcLaw; infer_instance

/-- (d6 4a′) `bootIcLaw` at equal rows. -/
theorem bootIcLaw_eqQ {cl : Cluster} {P : BParams} {md : BMode HasLC.hasLC GF} {Q Q' : BNames → w64 → IProp GF}
    (h : Q = Q') : bootIcLaw (GF := GF) cl P md Q ⊢ bootIcLaw cl P md Q' := by
  subst h; exact .rfl

/-- `openPre`'s fresh-names update in the mode `md`, from the plain one and the certificate law `bootIcLaw … md` at
the arm's names. (hNS H7, N4 (k)) At every inode the open may report (`md.at i0`). (d6 4a′) At the caller's row `Q`. -/
theorem bootIcLaw_fresh (cl : Cluster) (P : BParams) (md : BModeF HasLC.hasLC GF) (D : Data) (γA : ApplyNames)
    (π : ApplyPhys) (gx : GName) (Ir' : BNames → IProp GF) (K : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True)) :
    ⊢ □ (∀ i : Fs.Ino, bootIcLaw cl P (md.at i) Q) -∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ mvcc.api.mvccW gx ∗
        batchLockInv (γA.withPh (futPhys π γ)) (metaTMR cl (futPhys π γ) γ P (Ir' γ) (Q γ)) ∗ K γ ∗
        hkcLaw γ P (mvcc.api.mvccW gx) (batchLockInv (γA.withPh (futPhys π γ)) (metaTMR cl (futPhys π γ) γ P (Ir' γ) (Q γ)))) -∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ mvcc.api.mvccW gx ∗
        batchLockInv (γA.withPh (futPhys π γ)) (metaTMR cl (futPhys π γ) γ P (Ir' γ) (Q γ)) ∗ K γ ∗
        kbIcM P (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γA.withPh (futPhys π γB)) (metaTMR cl (futPhys π γB) γB P (Ir' γB) (Q γB))) (md.at i0) γ ∗
        hkcLaw γ P (mvcc.api.mvccW gx) (batchLockInv (γA.withPh (futPhys π γ)) (metaTMR cl (futPhys π γ) γ P (Ir' γ) (Q γ)))) := by
  iintro #Hl Hmk %i0 %γ Hin
  imod Hmk $$ %γ Hin with ⟨HW, HPk, HK, Hhl⟩
  imodintro
  iframe HW HPk HK Hhl
  ihave Hl0 := Hl $$ %i0
  iunfold bootIcLaw at Hl0
  iapply Hl0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- (B4-R R4, 2026-12-06, ledger "`bootstrapBackend.specRestartAtM`") **`bootstrapBackend`'s restart arm with the
backend's opens in any mode** (`bootstrapBackend.specRestartAtM nt Fw Ph Tk`), over `recoverSnapshot.specAtM`:
the restart arm's steps (until R6 also `wp_proofRestartAt`'s), with the file input `Fx` (its `Exist` the spec's premise), the first open in the mode
`md0` (`newFileM` from `Fx`, `openPre`'s update with the certificate law `bootIcLaw … md0`), the stop run before
`recoverSnapshot` on the recovery branch (the open's output at `Qs`), the recovery's and the revival's bundles from the
caller's laws (`bkRecParts`), and the posts at the open's output (`bootBackendRowsRX`, `bootBackendNewM`). -/
theorem bootstrapBackend.wp_proofRestartAtM (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) rd)
    (hRT0 : bootstrapBackend.metaRT0.law (GF := GF))
    (hRS : recoverSnapshot.specAtM (GF := GF) (hG := hG) nt Fw FwT Ph Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAtM (GF := GF) (hG := hG) nt Fw FwT Ph Tk rd := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q Fx md0 ik Qu0 Qc0 Qs Kp c1 s1 F c2 s2 bmJ QuJ QcJ QrJ hdd
    hcfg hN hdbo hnt hfr1 hfr hQm hExH
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, #Htp, %hprem, Hfile, HnewF, #HicL0, #HicLJ, #Hstop, HKp, #HrecL, #Hpr0, Hfiles,
    #HFws, #HFwc, Harea, HRS, #HRSp, #Hph, HRk, Htw, HLB, HIr, HQ⟩
  obtain ⟨hadir, hadne, hia, hca, hpf, hsok, ⟨hm0, hsv0⟩, hms, hDs⟩ := hprem
  -- (d6 §13.10) the caller's row for the backend `bootstrapBackend` ends with: the first open's when it is kept
  -- (`Ir0`), the recovery's when the backend is behind the snapshot (`IrN`)
  obtain ⟨Ir0, IrN, hIr0, hIrN, hIr0t, hIrNt⟩ : ∃ Ir0 IrN : backend.BNames → IProp GF,
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = Ir) ∧ (uint.Z m0.1 < uint.Z σ.base.index' → IrN = Ir) ∧
      (uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = fun _ => iprop(True)) ∧
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → IrN = fun _ => iprop(True)) := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · exact ⟨fun _ => iprop(True), Ir, fun h' => absurd h h', fun _ => rfl, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨Ir, fun _ => iprop(True), fun _ => rfl, fun h' => absurd h' h, fun h' => absurd h' h, fun _ => rfl⟩
  ihave ⟨HIr0, HIrN⟩ : iprop((∀ γB : backend.BNames, Ir0 γB) ∗ (∀ γB : backend.BNames, IrN γB)) $$ [HIr]
  · by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hIr0t h, hIrN h]
      iframe HIr
      iintro %_; itrivial
    · rw [hIr0 h, hIrNt h]
      iframe HIr
      iintro %_; itrivial
  -- (d6 4a′) the caller's index-indexed row split the same way (`Q0` the kept backend's, at `m0.1`; `QN` the
  -- recovered one's, at `ms.1`), each with its open's certificate law and mover
  obtain ⟨Q0, hQ0d⟩ : ∃ Q0 : backend.BNames → w64 → IProp GF,
      Q0 = if uint.Z m0.1 < uint.Z σ.base.index' then fun _ _ => iprop(True) else Q := ⟨_, rfl⟩
  obtain ⟨QN, hQNd⟩ : ∃ QN : backend.BNames → w64 → IProp GF,
      QN = if uint.Z m0.1 < uint.Z σ.base.index' then Q else fun _ _ => iprop(True) := ⟨_, rfl⟩
  have hQ0 : ¬ uint.Z m0.1 < uint.Z σ.base.index' → Q0 = Q := fun h => by rw [hQ0d, ite_eq_right h]
  have hQN : uint.Z m0.1 < uint.Z σ.base.index' → QN = Q := fun h => by rw [hQNd, ite_eq_left h]
  have hQ0t : uint.Z m0.1 < uint.Z σ.base.index' → Q0 = fun _ _ => iprop(True) := fun h => by rw [hQ0d, ite_eq_left h]
  have hQNt : ¬ uint.Z m0.1 < uint.Z σ.base.index' → QN = fun _ _ => iprop(True) := fun h => by rw [hQNd, ite_eq_right h]
  have hQ0m : bootQMono Q0 := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQ0t h]; exact bootQMono_true
    · rw [hQ0 h]; exact hQm
  have hQNm : bootQMono QN := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQN h]; exact hQm
    · rw [hQNt h]; exact bootQMono_true
  ihave #HicQ0 : iprop(□ ∀ i : Fs.Ino, bootIcLaw cl (bootP (storage.openLimit cfg)) (md0.at i) Q0) $$ []
  · rw [hQ0d]; iexact HicL0
  ihave ⟨HQ0, HQN⟩ : iprop((∀ γB : backend.BNames, Q0 γB m0.1) ∗ (∀ γB : backend.BNames, QN γB ms.1)) $$ [HQ]
  · by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQ0t h, hQN h]
      isplitr
      · iintro %_; itrivial
      have hidx : (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1) = ms.1 := ite_eq_left h
      rw [hidx]
      iexact HQ
    · rw [hQ0 h, hQNt h]
      isplitl [HQ]
      · have hidx : (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1) = m0.1 := ite_eq_right h
        rw [hidx]
        iexact HQ
      · iintro %_; itrivial
  ihave HIrN : iprop((∀ γB : backend.BNames, IrN γB) ∗ (∀ γB : backend.BNames, QN γB ms.1)) $$ [HIrN HQN]
  · iframe HIrN HQN
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  -- `fileutil.Exist(cfg.BackendPath())`: `beExist`, false only on no file (the empty data)
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hExH $$ [$Hfupkg $Hfile] as %beE ⟨Hfile, %hbeE⟩
  (try wp_auto)
  -- `cindex.NewConsistentIndex(nil)`
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  -- `storage.NewBackendHooks(cfg.Logger, ci)`
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  -- the apply protocol's names: a placeholder current backend (never opened, index `0`), and the boot
  -- backend's physical names `π0` at the image's meta keys `m0`, announced at the open (`snap_create`),
  -- made current by `ci.SetBackend` (a boot swap)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  imod (ghostVar_alloc (GF := GF) m0.1) with ⟨%γmtB, HmtB⟩
  icases ghostVar_halves γmtB _ $$ HmtB with ⟨HmtBa, HmtBb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  -- (claim tie step 4) the boot backend's claim ghost, at the image's claim
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D)) with ⟨%γck0, HckB⟩
  -- (I-L, the fold) the boot backend's counter at its opened stored index; the batch lock's half is dropped
  imod (lsOwn_alloc (GF := GF) (uint.nat m0.1)) with ⟨%γls0, Hls0, -⟩
  -- (I-L, backend-il lead 13) the lock generation's floor at the opened stored index
  imod (srvLockQ_alloc (GF := GF) m0.1) with ⟨%γq0, Hq0, -⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmtB, γwr0, γpd0, m0, γmtB, γmtB, γmtB, metaRaftTermOf D, γck0, γls0, γq0, γmtB, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HesPkg1 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmS := bootstrapBackend.metaSnap.rowsAt hMS cl γ0 hγrd Lk $$ [$Hinv $HesPkg1]
  have hr0 : metaRaftTermOf D = π0.rk0 := rfl
  ihave Hcreate := snap_create (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γ0 π0 (bootP (storage.openLimit cfg)) D
    (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir0) (Q := Q0) $$ HmS Hpr0 Hinv Hpd0 HmtBa HckB HlateW HIr0 HQ0 Hq0
  ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir0) (Q := Q0)
    (hQ := hQ0m)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
  -- `storage.OpenBackend(cfg, beHooks)`: the image's file (or the empty one)
  wp_apply (hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
      (snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) D Ir0 Q0) md0 Qu0 (fun x => iprop(⌜x.2 = ik⌝ ∗ Qc0))
      (fun _ _ => iprop(True)) (fun _ _ => iprop(True)))
      $$ [Hfile HnewF Hcreate]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfile HnewF]
    · iapply HnewF $$ Hfile
    iapply storage.openPreR_of_openPre
    iunfold storage.openPre
    iframe Hfg Hhooks Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iapply (bootIcLaw_fresh cl (bootP (storage.openLimit cfg)) md0 D γ0 π0 gx Ir0
      (snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) D Ir0 Q0) Q0) $$ HicQ0 Hcreate
  (try wp_auto)
  -- (hNS H7, N4 (k)) the open's output pinned to the kept file's inode `ik`
  icases openOutM_pin $$ Hpath with ⟨%htag, Hpath⟩
  rw [htag]
  iunfold backend.newPostKM at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ b $$ HnBS
  iunfold snapOpenK at HnK
  icases HnK with ⟨HnCls, HnCk, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
  -- (fsdir, 2026-12-09, the fork's ffcd2bf) `if !beExist { syncBackendDir(cfg) }`: the backend's directory synced
  -- over the open's output (`wp_syncBackendDir_out`), which comes back; no error, so `err` stays `nil` (`!beE` named
  -- `nb`, so that `wp_join`'s `wp_if_destruct` splits on it)
  generalize hnb : (!beE) = nb
  wp_join with [Hpath err]
  · wp_apply (wp_syncBackendDir_out hSBD cfg hdd) $$ [$Hpkg $Hpath] as Hpath
    (try wp_auto)
    wp_join_done
  -- `ci.SetBackend(be)`: a boot swap to the boot backend's names (the placeholder made dead)
  let π' := futPhys π0 γB
  have hok : stOk (γ0.withPh π') ⟨W64 0, m0.1, W64 0, false⟩ := by
    refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
  have hle : uint.Z (ciEff γ0 (W64 0)) ≤ uint.Z π'.m0.1 := by
    simp only [ciEff, ↓reduceIte, hγm0]; word
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (wp_ci_swapBoot hSB γ0 cil ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, m0.1, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl hok hle (by first | rfl | simp [π']) (Lk := Lk))
    $$ [Hst Hown Hrt0 HmtBb Hwr0 Hls' Htcf Hbtok HmtP] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0⟩
  · iframe HisCI0 Hinv Hst Hown Hrt0 Hwr0 Hls' Htcf Hidxf Hbtok HmtP
    iexact HmtBb
  (try wp_auto)
  let γA := γ0.withPh π'
  ihave #HinvA : inv applyN (consInv (GF := GF) γA TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) γA TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
  ihave #HisCIA : isCI cil γA.ci (srvCIP cl γA.reg γA.dn) $$ []
  · iexact HisCI0
  -- (S4-A) the boot backend's opened index minted as the boot's index: the load's supply
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  rw [show bootTok (GF := GF) γ0 = bootTok γA from rfl]
  imod boot_mint (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi⟩
  ihave Hst : applyThread (GF := GF) γA ⟨W64 0, m0.1, W64 0, false⟩ $$ [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  ihave #Hsup : iprop(⌜γA.m0.1 = W64 0⌝ ∨ □ srvCIP (GF := GF) cl γ0.reg γ0.dn γA.m0.1 γA.m0.2 (W64 0)) $$ []
  · icases Hpr0 with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; imodintro
      iunfold srvCIP
      iframe h
      iright; iexact Hbi
  -- the boot backend's payment rights, back from the futures
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  -- `schema.CreateMetaBucket(be.BatchTx())`
  wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ (fun _ => iprop(True)) b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  -- `if cfg.BootstrapDefragThresholdMegabytes != 0`: not taken (`bootCfgOk`)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  -- `ci.ConsistentIndex()` for the log line: the opened index `m0.1`, loaded at raft term `0` (the supply)
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  wp_apply (wp_ci_getAt (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) γA cil γB
      (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, m0.1, W64 0, false⟩ rfl (Lk := Lk) (M := bootTok γA)
      (hM := lkMoveK_boot γA Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · iexact HinvA
    icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded γA ⟨W64 0, m0.1, W64 0, false⟩ = ⟨m0.1, m0.1, W64 0, false⟩ := by
    simp [stLoaded, γA, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  -- `if haveWAL`: taken
  -- the recovery's physical names for the snapshot's backend, at its meta keys `ms`, and its store's
  -- registration
  imod (ghostVar_alloc (GF := GF) ms.1) with ⟨%γmtN, HmtN⟩
  icases ghostVar_halves γmtN _ $$ HmtN with ⟨HmtNa, HmtNb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrN, HwrN⟩
  -- (I-L, the fold) the snapshot backend's counter at its opened stored index; the batch lock's half is dropped
  imod (lsOwn_alloc (GF := GF) (uint.nat ms.1)) with ⟨%γlsN, HlsN0, -⟩
  imod (srvLockQ_alloc (GF := GF) ms.1) with ⟨%γqN, HqN, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γpdN, HpdN⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) Ds)) with ⟨%γckN, HckN⟩
  imod hWA with ⟨%gx2, HwReg2, HlateW2⟩
  let πN : ApplyPhys := ⟨γmtN, γwrN, γpdN, ms, γmtN, γmtN, γmtN, metaRaftTermOf Ds, γckN, γlsN, γqN, γmtN, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  -- (I-L, backend-il lead 13) the claim ghost and the floor travel together to the snapshot open's creation step
  ihave HckN : iprop(dghostVar (GF := GF) γckN (DFrac.own 1) (claimOfP (bootP (storage.openLimit cfg)) Ds) ∗
      srvLockQ γqN ms.1) $$ [HckN HqN]
  · iframe HckN HqN
  ihave HlsN : lsOwn (GF := GF) πN $$ [HlsN0]
  · iunfold lsOwn; iexact HlsN0
  ihave #HesPkg2 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmSA := bootstrapBackend.metaSnap.rowsAt hMS cl γA hγrd Lk $$ [$HinvA $HesPkg2]
  -- (W68 lead 3) the RT0 observation of the opened backend, at the open (`bootstrapBackend.metaRT0.law`)
  ihave #HrtA := hRT0 γA TRow.triv Lk $$ [$HinvA $HesPkg2]
  have hHrtAP : ciKeys (bootP (storage.openLimit cfg)) ∧ γA.ph.hkc = γB.hkc ∧ γA.ph.rs = γA.ci.rs :=
    ⟨hciK, rfl, (by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci]))⟩
  ihave #HrtA := HrtA $$ %γB %(bootP (storage.openLimit cfg)) %hHrtAP HnB
  ihave #HrtAx := HrtA
  iunfold bootMetaAtRT0 at HrtAx
  icases HrtAx with ⟨-, #HrtAx⟩
  ihave #HhooksN := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πN cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx2) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := IrN) (Q := QN)
    (hQ := hQNm)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
  have hws : bootWinSt γA ⟨m0.1, m0.1, W64 0, false⟩ := ⟨rfl, Or.inr rfl⟩
  have hbe : beE = false → γA.m0.1 = W64 0 := by
    intro h
    have hD := hbeE h
    have h1 := hm0.1
    rw [hD] at h1
    show m0.1 = W64 0
    rcases Classical.em (m0.1 = W64 0) with h0 | hne
    · exact h0
    · unfold encMeta at h1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at h1
      simp [backend.dget] at h1
  -- (S6) the files maybe torn (`nt` false): a backend file, so `beExist`
  have hbeT : nt = false → beE = true := by
    intro h
    cases beE
    · exact absurd (hbeE rfl) (hnt h).1
    · rfl
  -- the reader slot lent to `recoverSnapshot` when `beExist`, else held with the rest
  ihave ⟨HslE, HslN⟩ : iprop((if beE then iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
        bootMetaAt γA γB (bootP (storage.openLimit cfg)) b (rsbBe b)) else iprop(True)) ∗
      (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b)) $$ [Hsl]
  · cases beE
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hsl
    · simp only [↓reduceIte]
      iframe Hsl
      iunfold bootMetaAt
      isplitr
      · ipureintro; exact Hbq
      iexact Hmeta
  -- the stop on the recovery branch, before `recoverSnapshot`: the open's output at `Qx` (`Qs` there, `Qc0` else)
  obtain ⟨Qx, hQx1, hQx2⟩ : ∃ Qx : IProp GF, (uint.Z m0.1 < uint.Z σ.base.index' → Qx = Qs) ∧
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → Qx = Qc0) := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · exact ⟨Qs, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨Qc0, fun h' => absurd h' h, fun _ => rfl⟩
  ihave Hpath := openOutM_toQx hQx1 hQx2 $$ Hstop Hpath
  -- (R14) the files at the frame `recoverSnapshot` reads them through (`Qx`'s), and back
  ihave ⟨#HFxa, #HFxb⟩ : iprop(□ (Fw (openFrameM md0 Qc0) a id cid σ Hs -∗ Fw (openFrameM md0 Qx) a id cid σ Hs) ∗
      □ (Fw (openFrameM md0 Qx) a id cid σ Hs -∗ Fw (openFrameM md0 Qc0) a id cid σ Hs)) $$ []
  · by_cases hr : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQx1 hr]
      isplitl
      · imodintro; iexact HFws
      · imodintro; iexact HFwc
    · rw [hQx2 hr]
      isplitl
      · iintro !> Hf; iexact Hf
      · iintro !> Hf; iexact Hf
  ihave Hfiles := HFxa $$ Hfiles
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hpath := Hpath $$ Hnc
  imod Hpath with ⟨Hnc, Hpath⟩
  imodintro
  iframe Hnc
  wp_apply (hRS cfg b bh cil beE a id cid σ Hs qp (srvCIP cl γ0.reg γ0.dn) γA ⟨m0.1, m0.1, W64 0, false⟩
      (W64 0) γB (bootP (storage.openLimit cfg)) (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) iprop(True)
      (md0.at ik).tagOf
      cl πN (bootP (storage.openLimit cfg)) Ds (fun _ => mvcc.api.mvccW gx2) γB.db R' Rk
      iprop((⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') c1 js F R') ∗
        backend.bOpen γB (1 : Qp).half ∗
        backend.rdOpenRest γB ∗
        iprop(openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) cfg.UnsafeNoFsync' (fun _ => Qx)
            ik md0 ∗ Kp) ∗
        ghostVar γmtN (1 : Qp).half ms.1 ∗ ghostVar γmtN (1 : Qp).half ms.1 ∗
        dghostVar γwrN (DFrac.own 1) false ∗ lsOwn πN ∗ token γpdN ∗
        (dghostVar γckN (DFrac.own 1) (claimOfP (bootP (storage.openLimit cfg)) Ds) ∗ srvLockQ γqN ms.1) ∗
        mvcc.api.mvccW gx2 ∗
        (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b) ∗
        ((∀ γB' : backend.BNames, IrN γB') ∗ (∀ γB' : backend.BNames, QN γB' ms.1)) ∗ Rk) (Lk := Lk) (Ir := IrN)
      (Qm := QN)
      (openFrameM md0 Qx) c1 s1 F c2 s2 (bmJ σ.base.index' Ds) (QuJ σ.base.index') (QcJ σ.base.index') (QrJ σ.base.index' Ds)
      (fun p D1 => bmJ p.1 D1) (fun p => QuJ p.1) (fun p => QcJ p.1)
      (fun p D1 => QrJ p.1 D1)
      -- (T+B1) the tie: the closed data's stored index below the snapshot's
      (fun j D0 => ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j)
      hdd hadir hadne hia hca hpf hws hbe hsok (fun h => ⟨hbeT h, hadir.trans (hnt h).2.1, (hnt h).2.2⟩) hms hfr1 hfr)
    $$ [Harea Hfiles Hst Hown Hrt Hbtok HslE HRS Hoh Hop Hos Hpath HKp HmtNa HmtNb HwrN HlsN HpdN HckN HlateW2 HslN HIrN HRk Htw]
    as %sn %be' %err' ⟨Harea, Hbtok, Hr⟩
  · iframe Harea Hfiles Hst Hown Hrt Hbtok HslE HisCI0 HinvA Hzlg
    ihave HoR : backend.rdOpenRest (GF := GF) γB $$ [Hop Hos]
    · iunfold backend.rdOpenRest; iframe Hop Hos
    iframe HRS Hoh HoR Hpath HKp HmtNa HmtNb HwrN HlsN HpdN HckN HlateW2 HslN HIrN HRk
    isplitr
    · iintro !> Hbl
      iunfold batchLockInv at Hbl
      icases Hbl with ⟨%mm, Hm, -⟩
      iexists _; iexact Hm
    isplitr
    · iexact Hsup
    -- (R14) the files' frame lent out of the open's output
    isplitr
    · iintro ⟨HRS, Hoh, HoR, ⟨Hpath, HKp⟩, HmtNa, HmtNb, HwrN, HlsN, HpdN, HckN, HlateW2, Hsl'', HIrN, HRk⟩
      icases openOutM_frame $$ Hpath with ⟨HQ, Hpb⟩
      iframe HQ
      iintro HQ
      ihave Hpath := Hpb $$ HQ
      iframe HRS Hoh HoR Hpath HKp HmtNa HmtNb HwrN HlsN HpdN HckN HlateW2 Hsl'' HIrN HRk
    isplitr
    · iintro %hlt Hsl' ⟨HRS, Hoh, HoR, Hpath, HmtNa, HmtNb, HwrN, HlsN, HpdN, HckN, HlateW2, Hsl'', HIrN, HRk⟩ %md %hmd
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
        · simp only [↓reduceIte]; iexact Hsl'
      iunfold metaSlot at Hslot
      icases Hslot with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ispecialize HRS $$ %hlt'
      icases HRS with ⟨%js, Hheld⟩
      ihave #HprN := HRSp $$ %hlt'
      icases HIrN with ⟨HIrN, HQN⟩
      icases HckN with ⟨HckN, HqN⟩
      ihave HcreateN := snap_create (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γA πN (bootP (storage.openLimit cfg)) Ds
        (mvcc.api.mvccW gx2) (hDs hlt').1 rfl hciK (Lk := Lk) (Ir := IrN) (Q := QN) $$ HmSA HprN HinvA HpdN HmtNa HckN
        HlateW2 HIrN HQN HqN
      ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
      ihave HoP : iprop(∀ is : Fs.Ino, storage.openPre (GF := GF) cfg (storage.hooksIface bh)
          (bootP (storage.openLimit cfg)) Ds
          (fun _ => mvcc.api.mvccW gx2)
          (fun γB' => batchLockInv (γA.withPh (futPhys πN γB'))
            (metaTMR cl (futPhys πN γB') γB' (bootP (storage.openLimit cfg)) (IrN γB') (QN γB')))
          (snapOpenK cl γA πN (bootP (storage.openLimit cfg)) Ds IrN QN) (bmJ σ.base.index' Ds is)) $$ [HcreateN]
      · iintro %is
        iunfold storage.openPre
        iframe Hfg HhooksN Hvoff Hzlg
        isplitr
        · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf (hDs hlt').1 (hDs hlt').2, rfl, hdd⟩
        ihave #HicN : iprop(□ ∀ i : Fs.Ino,
            bootIcLaw cl (bootP (storage.openLimit cfg)) ((bmJ σ.base.index' Ds is).at i) QN) $$ []
        · iintro !> %i
          ihave #HicN0 := HicLJ $$ %σ.base.index' %Ds %is %i
          iapply (bootIcLaw_eqQ (Q := if σ.base.index' = σ.base.index' then Q else fun _ _ => iprop(True))
            (Q' := QN) (by rw [ite_eq_left rfl, hQN hlt']))
          iexact HicN0
        iapply (bootIcLaw_fresh cl (bootP (storage.openLimit cfg)) (bmJ σ.base.index' Ds is) Ds γA πN gx2 IrN
          (snapOpenK cl γA πN (bootP (storage.openLimit cfg)) Ds IrN QN) QN) $$ HicN HcreateN
      -- the stopped open's output and `Kp` give the recovery's bundle (the caller's law)
      rw [hQx1 hlt']
      icases Hpath with ⟨Hpath, HKp⟩
      ihave Hbun := HrecL $$ %γB %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx) %(fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
        %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx2)
        %(fun γB' => batchLockInv (γA.withPh (futPhys πN γB'))
            (metaTMR cl (futPhys πN γB') γB' (bootP (storage.openLimit cfg)) (IrN γB') (QN γB'))) %js %hlt' HKp Hpath
      iunfold bkRecPartsQ at Hbun
      icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
      ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πN.m0.1 -∗
          ⌜πN.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πN.m0.1 πN.m0.2 (W64 0))) $$ []
      · iintro !> #Hb
        icases HprN with (%h | #h)
        · ileft; ipureintro; exact h
        · iright; imodintro
          iunfold srvCIP
          iframe h
          iright; iexact Hb
      iunfold recSnapPreM
      iunfold rsbRecPreMQ
      rw [hmd]
      iframe HmtNb HwrN HlsN Hsp HRk
      iexists (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))), iprop(True), (fun _ => iprop(True))
      iframe HnBS HnSC Hop1 Hcr HoP
      iexists js
      iframe Hheld
      iexists J
      iframe HpQ Hcont
      iintro %D0 #Hra %ht
      iapply HrenS $$ %D0 Hra %ht
    -- (S6) the torn law's input
    isplitr
    · iintro !>
      iexact Hph
    -- (T+B1) the tie law, proved after the revival (persistent: the protocol's invariant only)
    isplitl
    rotate_left
    · -- at the stopped view of the old backend: its batch lock's meta keys at `D0` (the hook's own keys agree), the
      -- stored index's mirror at them, and the protocol in the boot window at the opened index (`consInvAt`)
      iintro !> %j %D0 %hj ⟨Hsv, Hst⟩
      iunfold backend.bStopView at Hsv
      icases Hsv with ⟨HW, HPk, HX, Hhk, Hrb, Hfk, HR⟩
      iunfold batchLockInv at HPk
      icases HPk with ⟨%mm, Hmt, HTM, Hbl⟩
      iunfold metaTMR at HTM
      icases HTM with ⟨⟨%S, Hhk', %hmS, Hrk⟩, HIrQ⟩
      iunfold backend.hkOwn at Hhk Hhk'
      icombine Hhk Hhk' gives %hhk
      have hmD0 : metaIs D0 mm := metaIs_of_hkData hciK hhk.2.symm hmS
      iinv HinvA with >Hci Hclose
      iunfold applyThread at Hst
      icases Hst with ⟨Hs, Hcur⟩
      icases consInv_open (Rw := TRow.triv) γA Lk $$ [$Hci $Hcur] with
        ⟨Hcur, Hcur', %l, %s', %mi, %w, Hpart, Hrest, #Hir, HL⟩
      icases Hpart with (Hat | Hfz)
      rotate_left
      · iexfalso
        iapply frozen_thread_false γA s' _ mi w $$ [$Hfz $Hs]
      iunfold consInvAt at Hat
      icases Hat with ⟨Hci', Hst', Hmt', Hwr', %h1, %h2, %h3, Hfl, Htk, Hhc', %hwm'⟩
      icombine Hs Hst' gives %hs
      icombine Hmt Hmt' gives %hm
      obtain ⟨-, hs⟩ := hs
      obtain ⟨-, hm⟩ := hm
      subst hs
      try simp only at h1 h2
      have hle : uint.Z mi ≤ uint.Z γA.m0.1 := by
        by_cases hk0 : m0.1 = W64 0
        · have e := h2 hk0
          subst e
          exact Int.le_refl _
        · exact h1 hk0
      have ht : ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j := ⟨mm, hmD0, by rw [hm]; word⟩
      imod Hclose $$ [Hcur' Hrest HL Hci' Hst' Hmt' Hwr' Hfl Htk Hhc'] with -
      · inext
        iapply consInv_close (Rw := TRow.triv) γA l (⟨m0.1, m0.1, W64 0, false⟩ : ApplyState)
          (⟨m0.1, m0.1, W64 0, false⟩ : ApplyState) mi w (Int.le_refl _) _ _ ⟨rfl, rfl⟩ Lk
        iframe Hcur' Hrest Hir HL
        ileft
        iunfold consInvAt
        iframe Hci' Hst' Hmt' Hwr' Hfl Htk Hhc'
        ipureintro
        exact ⟨h1, h2, h3, hwm'⟩
      imodintro
      isplitl [HW Hmt HIrQ Hhk Hhk' Hrk Hbl HX Hrb Hfk HR]
      · iunfold backend.bStopView
        iframe HW HX Hrb Hfk HR
        isplitr [Hhk]
        · iunfold batchLockInv
          iexists mm
          iframe Hmt Hbl
          iunfold metaTMR
          iframe HIrQ
          iexists S
          iunfold backend.hkOwn
          iframe Hhk' Hrk
          ipureintro; exact hmS
        · iunfold backend.hkOwn
          iexact Hhk
      isplitl [Hs Hcur]
      · iunfold applyThread
        iframe Hs Hcur
      ipureintro; exact ht
    -- (S6) the revival: the `.snap.db` of index `p.1` taken (the caller's take, from the token `Tk p.1`), the new
    -- backend's names at its meta keys
    iintro %p %md %hmd Hsv ⟨-, Hoh, HoR, Hpath, -, -, -, -, -, -, -, Hsl'', -, HRk⟩ Hlc Hnc
    obtain ⟨hmdI, hltm, hltb⟩ := hmd
    have hltm' : uint.Z m0.1 < uint.Z p.1 := hltm
    have hjj : uint.Z m0.1 < uint.Z p.1 ∧ uint.Z σ.base.index' < uint.Z p.1 := ⟨hltm', hltb⟩
    ihave Htk := Htw $$ %p.1 %hjj Hsv HRk Hlc Hnc
    imod Htk with ⟨Hnc, %Dj, %Rj, %c1R, %s1R, %js, %FR, %hfrR, Hheld, %hmJP, #HprJ, Hbw⟩
    obtain ⟨hmJ, hsvJ⟩ := hmJP
    -- the open's output stopped (on the kept branch the stop runs here), and the revival's bundle
    icases Hpath with ⟨Hpath, HKp⟩
    ihave Hpath := openOutM_toQs hQx1 hQx2 $$ Hstop Hpath
    ihave Hpath := Hpath $$ Hnc
    imod Hpath with ⟨Hnc, Hpath⟩
    imod (ghostVar_alloc (GF := GF) p.1) with ⟨%γmtJ, HmtJ⟩
    icases ghostVar_halves γmtJ _ $$ HmtJ with ⟨HmtJa, HmtJb⟩
    imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrJ, HwrJ⟩
    imod (lsOwn_alloc (GF := GF) (uint.nat p.1)) with ⟨%γlsJ, HlsJ0, -⟩
    imod (srvLockQ_alloc (GF := GF) p.1) with ⟨%γqJ, HqJ, -⟩
    imod (token_alloc (GF := GF)) with ⟨%γpdJ, HpdJ⟩
    imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) Dj)) with ⟨%γckJ, HckJ⟩
    imod hWA with ⟨%gx3, -, HlateW3⟩
    let πJ : ApplyPhys := ⟨γmtJ, γwrJ, γpdJ, (p.1, metaTermOf Dj), γmtJ, γmtJ, γmtJ, metaRaftTermOf Dj, γckJ, γlsJ, γqJ, γmtJ, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
    ihave HlsJ : lsOwn (GF := GF) πJ $$ [HlsJ0]
    · iunfold lsOwn; iexact HlsJ0
    ihave #HhooksJ := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πJ cil
      (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx3) bh cfg.Logger' hciK hhP (Lk := Lk)
      $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
    ihave #HprJ' : iprop(⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl πJ.m0.1 πJ.m0.2) $$ []
    · iexact HprJ
    ihave Hbun := Hbw $$ %γB %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx) %(fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
      %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx3)
      %(fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
          (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)))) HKp Hpath
    iunfold bkRecPartsQ at Hbun
    icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
    imodintro
    iframe Hnc
    iexists πJ, Dj, (fun _ => mvcc.api.mvccW gx3), γB.db, Rj, iprop(True), c1R, s1R, FR
    isplitr
    · ipureintro; exact ⟨rfl, hfrR⟩
    iintro Hsl'
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
      · simp only [↓reduceIte]; iexact Hsl'
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave HcreateJ := snap_create (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γA πJ (bootP (storage.openLimit cfg)) Dj
      (mvcc.api.mvccW gx3) hmJ rfl hciK (Lk := Lk) $$ HmSA HprJ' HinvA HpdJ HmtJa HckJ HlateW3 [] [] HqJ
    · iintro %_; itrivial
    · iintro %_; itrivial
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
    ihave HoP : iprop(∀ is : Fs.Ino, storage.openPre (GF := GF) cfg (storage.hooksIface bh)
        (bootP (storage.openLimit cfg)) Dj
        (fun _ => mvcc.api.mvccW gx3)
        (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
          (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg))))
        (snapOpenK cl γA πJ (bootP (storage.openLimit cfg)) Dj) (bmJ p.1 Dj is)) $$ [HcreateJ]
    · iintro %is
      iunfold storage.openPre
      iframe Hfg HhooksJ Hvoff Hzlg
      isplitr
      · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hmJ hsvJ, rfl, hdd⟩
      have hne : p.1 ≠ σ.base.index' := fun h => by rw [h] at hltb; exact Int.lt_irrefl _ hltb
      ihave #HicJ : iprop(□ ∀ i : Fs.Ino, bootIcLaw cl (bootP (storage.openLimit cfg)) ((bmJ p.1 Dj is).at i)) $$ []
      · iintro !> %i
        ihave #HicJ0 := HicLJ $$ %p.1 %Dj %is %i
        iapply (bootIcLaw_eqQ (Q := if p.1 = σ.base.index' then Q else fun _ _ => iprop(True))
          (Q' := fun _ _ => iprop(True)) (ite_eq_right hne))
        iexact HicJ0
      iapply (bootIcLaw_fresh cl (bootP (storage.openLimit cfg)) (bmJ p.1 Dj is) Dj γA πJ gx3 (fun _ => iprop(True))
        (snapOpenK cl γA πJ (bootP (storage.openLimit cfg)) Dj)) $$ HicJ HcreateJ
    ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πJ.m0.1 -∗
        ⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πJ.m0.1 πJ.m0.2 (W64 0))) $$ []
    · iintro !> #Hb
      icases HprJ' with (%h | #h)
      · ileft; ipureintro; exact h
      · iright; imodintro
        iunfold srvCIP
        iframe h
        iright; iexact Hb
    iunfold recSnapPreM
    iunfold rsbRecPreMQ
    rw [hmdI]
    iframe HmtJb HwrJ HlsJ Hsp
    iexists (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))), iprop(True), (fun _ => iprop(True))
    iframe HnBS HnSC Hop1 Hcr HoP
    iexists js
    iframe Hheld
    iexists J
    iframe HpQ Hcont
    iintro %D0 #Hra %ht
    iapply HrenS $$ %D0 Hra %ht
  (try wp_auto)
  icases Hr with (⟨⟨%Herr, %Hsn, %Hbe'⟩, -, Hst, Hown, Hrt, HslE, HRh, -⟩ | ⟨%Herr, Hfiles, Hsn, Hr⟩ |
    Hto)
  · subst Hbe'
    obtain ⟨ei, rfl⟩ : ∃ ei, err' = GoInterface.ok ei := by
      cases err' with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    -- the deferred `be.Close()` (gap 4): the open token gathered back whole
    icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, -, -, HslN, -, -⟩
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
      · simp only [↓reduceIte]; iexact HslE
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
    wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) (fun _ => iprop(True)) (fun _ => iprop(True)) b iprop(True) iprop(True)
        (md0.at ik).tagOf)
      $$ [Hop1] as %ec -
    · iframe HnBS HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro
    intro h; cases h
  · subst Herr
    (try wp_auto)
    ihave Hfiles := HFxb $$ Hfiles
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ | Hr)
    · subst Hbe'
      obtain rfl := hIr0 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)
      obtain rfl := hQ0 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)
      rw [hQx2 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)]
      imod boot_end (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok with #HbtEnd
      icases HRh with ⟨HRS, Hoh, HoR, Hpath, -, -, -, -, -, -, -, HslN, -, HRk⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · (try wp_auto)
        -- the post, at `γA`, the opened backend
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        icases Hpath with ⟨Hpath, HKp⟩
        iframe HRS HKp
        isplitr
        · ipureintro
          exact ⟨hle, rfl, rfl⟩
        ihave Hpath := openOutM_congr rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir0 γB') (Q0 γB'))) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        · iunfold bootBackendNewM
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft
          iframe HwbL HoAB
      · -- `beExist`
        -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
        ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) b $$ HnB
        wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (fun _ => iprop(True)) b) $$ [$Hbpkg $HnB] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
        -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
        ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
        · iexact Hst
        ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iexact Hmeta
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          -- the error: logged, returned, the deferred `be.Close()`
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
          · iframe Hos HoM
          ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
          · iframe Hoh Hop Hos
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg)) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
          wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) (fun _ => iprop(True)) (fun _ => iprop(True)) b iprop(True) iprop(True) (md0.at ik).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS HnSC Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        -- the post, at `γA`, the opened backend
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        icases Hpath with ⟨Hpath, HKp⟩
        iframe HRS HKp
        isplitr
        · ipureintro
          exact ⟨hle, rfl, rfl⟩
        ihave Hpath := openOutM_congr rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir0 γB') (Q0 γB'))) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        · iunfold bootBackendNewM
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft
          iframe HwbL HoAB
    · icases Hr with ⟨%hlt, -, HRk, -, %is, %b2, %γB2, %i1, %Hbe', Hst, #Hregd, Hown, Hrt, HrN, #HhkN, HpathN, HR',
        #HbfN, Hren⟩
      subst Hbe'
      obtain rfl := hIrN (by exact hlt)
      obtain rfl := hQN (by exact hlt)
      let γA2 := γA.withPh (futPhys πN γB2)
      ihave #HinvA2 : inv applyN (consInv (GF := GF) γA2 TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) γA2 TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      ihave #HesPkg3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #HmSA2 := bootstrapBackend.metaSnap.rowsAt hMS cl γA2 hγrd Lk $$ [$HinvA2 $HesPkg3]
      -- the load's supply at the snapshot's index: its pair (`HRSp`) and the boot index, minted before the
      -- boot ends
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok γA2 from rfl]
      imod boot_mint (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi2⟩
      imod boot_end (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok with #HbtEnd2
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ihave #HprN := HRSp $$ %hlt'
      ihave #Hsup2 : iprop(⌜(if beE then ms.1 else W64 0) = γA2.m0.1 ∨ (if beE then ms.1 else W64 0) = W64 0⌝ ∗
          ciLoadSup (GF := GF) cl γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩) $$ []
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · ipureintro; simp
          iunfold ciLoadSup
          icases HprN with (%h | #h)
          · ileft; ipureintro
            show (stLoaded γA2 ⟨W64 0, ms.1, W64 0, false⟩ = ⟨W64 0, ms.1, W64 0, false⟩)
            simp [stLoaded]; exact h
          · iright; imodintro; iframe h; iexact Hbi2
        · simp only [↓reduceIte]
          isplitr
          · ipureintro; left; rfl
          iapply ciLoadSup_of_loaded
          simp [stLoaded, γA2, πN]
      ihave Hst : applyThread (GF := GF) γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩ $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      -- the snapshot's backend: the constructor's post and its payment rights
      iunfold recSnapNewM at HrN
      icases HrN with ⟨HrN, #HbmN, HnCk2⟩
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnBS2, #HnSC2, ⟨Ho2, Hwb2a⟩, HnV2, HnH2, HnRB2, HnRd2, HnDl2, HnFk2, HnSr2, HnTok2, HnOk2⟩
      ihave #HnB2 := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HnBS2
      ihave #HrtA2 := hRT0 γA2 TRow.triv Lk $$ [$HinvA2 $HesPkg3]
      have hHrtA2P : ciKeys (bootP (storage.openLimit cfg)) ∧ γA2.ph.hkc = γB2.hkc ∧ γA2.ph.rs = γA2.ci.rs :=
        ⟨hciK, rfl, (by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci]))⟩
      ihave #HrtA2 := HrtA2 $$ %γB2 %(bootP (storage.openLimit cfg)) %hHrtA2P HnB2
      ihave #HrtA2x := HrtA2
      iunfold bootMetaAtRT0 at HrtA2x
      icases HrtA2x with ⟨-, #HrtA2x⟩
      ihave #HbmN' := HbmN
      iunfold bootMetaAt at HbmN'
      icases HbmN' with ⟨%HbqN, -⟩
      icases toks_take γB2.wb backend.wbInit (N + 7) (by omega) $$ Hwb2a with ⟨Hwb2a, HwbL2⟩
      icases toks_take γB2.wb _ 1 (by omega) $$ Hwb2a with ⟨-, Hwb1N⟩
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨HnRd2, HrdM⟩
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdM HoM]
      · iunfold metaSlot; iframe HrdM HoM
      wp_if_destruct
      · (try wp_auto)
        -- the post, at `γA2`, the snapshot's backend
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, (hDs hlt).1, rfl⟩
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        isplitr
        · ipureintro
          exact ⟨hlt, rfl, rfl⟩
        iexists is, i1
        ihave HpathN := openOutM_congr rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx2)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πN γB))
            (metaTMR cl (futPhys πN γB) γB (bootP (storage.openLimit cfg)) (IrN γB) (QN γB)))
          (γ' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gx2 (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P (IrN γB') (QN γB'))) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; first | exact hk | simp
            iexact Hls
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact HbqN | rfl
            first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewM
          isplitr [HnCk2]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk2
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
          iunfold bootLeft
          iframe HwbL2 HoAB
      · -- `beExist`
        -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
        ihave #HmSz := backend.metricsInv_of_isBackend γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2))) b2 $$ HnB2
        wp_apply (hSize b2) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2))) (fun _ => iprop(True)) b2) $$ [$Hbpkg $HnB2] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
        -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
        ihave Hst : applyThread (GF := GF) (γA2) ⟨ms.1, γA2.m0.1, W64 0, false⟩ $$ [Hst]
        · try simp only [↓reduceIte]
          iexact Hst
        ihave #HmV := bootMetaAt_gate (γA2) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨ms.1, γA2.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp [γA2, πN] | simp [γA2, πN, futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvA2 []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iunfold bootMetaAt at HbmN
          icases HbmN with ⟨-, #HbmN⟩
          iexact HbmN
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA2.m0)
            iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread γA2 ⟨ms.1, γA2.m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          -- the error: logged, returned, the deferred `be.Close()`
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot2
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
          · iframe Hos2 HoM
          ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
          · iframe Hoh2 Hop2 Hos2
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg)) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2))) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2))) iprop(True) b2
          wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2))) (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2))) iprop(True) (fun _ => iprop(True)) (fun _ => iprop(True)) b2 iprop(True) iprop(True) ((bmJ σ.base.index' Ds is).at i1).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS2 HnSC2 Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        -- the post, at `γA2`, the snapshot's backend
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, (hDs hlt).1, rfl⟩
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        isplitr
        · ipureintro
          exact ⟨hlt, rfl, rfl⟩
        iexists is, i1
        ihave HpathN := openOutM_congr rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx2)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πN γB))
            (metaTMR cl (futPhys πN γB) γB (bootP (storage.openLimit cfg)) (IrN γB) (QN γB)))
          (γ' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gx2 (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P (IrN γB') (QN γB'))) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; exact hk
            first | iexact Hls | (iExactEq Hls; simp)
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact HbqN | rfl
            first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewM
          isplitr [HnCk2]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk2
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
          iunfold bootLeft
          iframe HwbL2 HoAB
  · -- (S6) the files torn: the snapshot at a pair `p` above the files' base index (`nt` false: a backend file)
    icases Hto with ⟨%Herr, Hft, %p, %hpb, Hsn, Hr⟩
    obtain ⟨Herr, hntF⟩ := Herr
    subst Herr
    have hbeT := hbeT hntF
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ |
      ⟨%hlt, %π1, %D1, %W1, %γd1, %R1, %K1, %hπ1, -, -, -, %is, %b2, %γB2, %i1, %Hbe', Hst, -, Hown, Hrt, HrN, -, -, -, -, -⟩)
    · -- the skip: the opened backend kept
      subst Hbe'
      icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, -, -, HslN, -, -⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · exfalso; simp at hbeT
      -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
      ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) b $$ HnB
      wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
      wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (fun _ => iprop(True)) b) $$ [$Hbpkg $HnB] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
      -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
      ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
      · iexact Hst
      ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
      · iunfold bootMetaAt
        isplitr
        · ipureintro; rfl
        iexact Hmeta
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
          iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
      · iapply pureMeta_viewOpen
      iunfold metaSlot at Hslot
      icases Hslot with ⟨HrdV, HoV⟩
      (try wp_auto)
      cases ev with
      | ok ei =>
        -- the error: logged, returned, the deferred `be.Close()`
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoV]
        · iframe Hos HoV
        ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg)) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
        wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) (fun _ => iprop(True)) (fun _ => iprop(True)) b iprop(True) iprop(True) (md0.at ik).tagOf) $$ [Hop1] as %ec2 -
        · iframe HnBS HnSC Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro
        intro h; cases h
      | nil =>
      (try wp_auto)
      iapply HΦ
      iright; iright
      iframe Harea Hft
      isplitr
      · ipureintro; exact ⟨rfl, hntF⟩
      iexists _, p
      iframe «$r0»
      isplitr
      · ipureintro; exact hpb
      iexact Hsn
    · -- the recovery at `p`: the revival's backend
      subst Hbe'
      iunfold recSnapNewM at HrN
      icases HrN with ⟨HrN, #HbmN, -⟩
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnBS2, #HnSC2, ⟨Ho2, -⟩, -, -, -, HnRd2, -, -, -, -⟩
      ihave #HnB2 := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HnBS2
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨-, HrdV⟩
      wp_if_destruct
      · exfalso; simp at hbeT
      -- `be.Size()`, `be.SizeInUse()`, the log line (no effect)
      ihave #HmSz := backend.metricsInv_of_isBackend γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) b2 $$ HnB2
      wp_apply (hSize b2) $$ [$Hbpkg $HmSz] as %s1 -
      wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) (fun _ => iprop(True)) b2) $$ [$Hbpkg $HnB2] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      -- `schema.Validate(cfg.Logger, be.ReadTx())`: the boot window's meta reads, at the pure view of the
      -- loaded pair (`bootMetaAt_gate`), the reader slot and the apply thread's half lent to the reader
      ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ $$ [Hst]
      · try simp only [↓reduceIte]
        iexact Hst
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdV HoM]
      · iunfold metaSlot; iframe HrdV HoM
      ihave #HinvB2 : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]
        iexact Hinv
      ihave #HmV := bootMetaAt_gate (γA.withPh (futPhys π1 γB2)) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp | simp [futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvB2 []
      · iunfold bootMetaAt
        isplitr
        · ipureintro; rfl
        iunfold bootMetaAt at HbmN
        icases HbmN with ⟨-, #HbmN⟩
        iexact HbmN
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γA.withPh (futPhys π1 γB2)).m0)
          iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
      · iapply pureMeta_viewOpen
      iunfold metaSlot at Hslot2
      icases Hslot2 with ⟨HrdV, HoM⟩
      (try wp_auto)
      cases ev with
      | ok ei =>
        -- the error: logged, returned, the deferred `be.Close()`
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg)) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) iprop(True) b2
        wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (W1 γB2) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg)))) iprop(True) (fun _ => iprop(True)) (fun _ => iprop(True)) b2 iprop(True) iprop(True) ((bmJ p.1 D1 is).at i1).tagOf) $$ [Hop1] as %ec2 -
        · iframe HnBS2 HnSC2 Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro
        intro h; cases h
      | nil =>
      (try wp_auto)
      iapply HΦ
      iright; iright
      iframe Harea Hft
      isplitr
      · ipureintro; exact ⟨rfl, hntF⟩
      iexists _, p
      iframe «$r0»
      isplitr
      · ipureintro; exact hpb
      iexact Hsn

/-- (bootstrap restart S6, 2026-12-03, the fold of P1; B4-R R6, 2026-12-06: derived) **`bootstrapBackend`'s restart
arm at every files form** (`bootstrapBackend.specRestartAt nt Fw Ph Tk`), over `recoverSnapshot.specAtM nt Fw Ph Tk`:
`wp_proofRestartAtM`'s plain instance (`specRestartAt_of_M`). Its instances: `bootstrapBackend.spec`'s restart arm
(`wp_proof`, at the files not torn, over `recoverSnapshot.spec`) and `bootstrapBackend.wp_proofRestartT` (the crash
contract's files, maybe torn, over `recoverSnapshot.specT`). -/
theorem bootstrapBackend.wp_proofRestartAt (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) rd)
    (hRT0 : bootstrapBackend.metaRT0.law (GF := GF))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hRS : recoverSnapshot.specAtM (GF := GF) (hG := hG) nt (fun _ => Fw) walFilesTorn Ph Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) nt Fw Ph Tk rd :=
  bootstrapBackend.specRestartAt_of_M nt Fw Ph Tk rd hExH
    (bootstrapBackend.wp_proofRestartAtM nt (fun _ => Fw) walFilesTorn Ph Tk rd hBP hExF hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut
      hUR hID hName hSafe hWA hMS hRT0 hRS hSize hSIU hHB hI64 hStr hVal hErr hZE hClose hSBD)

/-- (hNS H7, N4) **A first start's pre-image reads nothing** (`∅`, or `CreateMetaBucket`'s empty `meta`). -/
theorem bkPreImage_dget {D : backend.Data} (h : bkImage.bkPreImage D) (n k : GoString) : backend.dget D n k = none := by
  rcases h with rfl | rfl
  · rfl
  · unfold backend.dget; rw [GMap.lookup_insert_eq_iff]; split <;> rfl

theorem bkPreImage_lookup {D : backend.Data} (h : bkImage.bkPreImage D) (n : GoString) : (D.lookup n).getD ∅ = ∅ := by
  rcases h with rfl | rfl
  · rfl
  · rw [GMap.lookup_insert_eq_iff]; split <;> rfl

theorem bkPreImage_metaIs {D : backend.Data} (h : bkImage.bkPreImage D) : metaIs D (W64 0, W64 0) := by
  unfold metaIs; rw [bkPreImage_dget h, bkPreImage_dget h]; exact ⟨rfl, rfl⟩

theorem bkPreImage_rk {D : backend.Data} (h : bkImage.bkPreImage D) : metaRaftTermOf D = none := by
  unfold metaRaftTermOf; rw [bkPreImage_dget h]

set_option maxRecDepth 100000 in
theorem bootstrapBackend.wp_proofFirstExist (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) rd)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirstExist (GF := GF) (hG := hG) rd := by
  intro _ _ cfg N cl Lk Ir Q Pr HkOk Fx mf D0 Qc0 Qo0 Qs0 xb hdd hcfg hN hdbo hQm hEx
  · wp_start as ⟨#Hzlg, Hfg, #Hvoff, #Htp, ⟨%hpre, Hfx, HnewF, #HolL, HQ, Hlaw⟩, HLB, HIr⟩
    wp_auto
    wp_apply (lc := 2) wp_with_defer as %defer defer
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamedSuffix Hcf "F"
    ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
    -- `fileutil.Exist(cfg.BackendPath())` on the file input (the spec's premise): `false` only on the empty data
    ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
    · iPkgInit
    wp_apply hEx $$ [$Hfupkg $Hfx] as %beE ⟨Hfx, %hbeE⟩
    (try wp_auto)
    -- `cindex.NewConsistentIndex(nil)`
    ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
    · iPkgInit
    -- (bootstrap restart S4-A) the apply protocol's registry and dead count, named by the pair predicate
    imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
    imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
    wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
    -- `storage.NewBackendHooks(cfg.Logger, ci)`
    ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
    · iPkgInit
    wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
      as %bh #Hbh
    (try wp_auto)
    -- the apply protocol's names: a placeholder current backend (never opened), and the boot
    -- backend's physical names `π0`, announced at the open (`snap_create`), made current by
    -- `ci.SetBackend` (`wp_ci_swap`)
    imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
    icases ghostVar_halves γmt0 _ $$ Hmt0 with ⟨Hmt0a, Hmt0b⟩
    imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
    imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
    imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D0)) with ⟨%γck0, Hck0⟩
    imod (lsOwn_alloc (GF := GF) (uint.nat (W64 0))) with ⟨%γls0, Hls0, HlsP⟩
    imod (srvLockQ_alloc (GF := GF) (W64 0)) with ⟨%γq0, Hq0, -⟩
    imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
      with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
    obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
    -- (keepfix (c)) a fresh backend: no raft-term key (`consInv_alloc`'s default `rk0 := none`)
    let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (W64 0, W64 0), γmt0, γmt0, γmt0, none, γck0, γls0, γq0, γmt0, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
    imod hWA with ⟨%gx, HwReg, HlateW⟩
    have hlim0 := hcfg.2.1
    have hlim1 := hcfg.2.2.1
    obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
      bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
    ihave #HesPkg4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HmS := bootstrapBackend.metaSnap.rowsAt hMS cl γ0 hγrd Lk $$ [$Hinv $HesPkg4]
    have hm0 : metaIs D0 π0.m0 := bkPreImage_metaIs hpre
    have hsv0 : mvcc.svKeyOk D0 := bkImage.svKeyOk_of_preImage hpre
    have hr0 : metaRaftTermOf D0 = π0.rk0 := bkPreImage_rk hpre
    ihave #Hpr0 : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair (GF := GF) cl π0.m0.1 π0.m0.2) $$ []
    · ileft; ipureintro; rfl
    ihave Hcreate := snap_create (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γ0 π0 (bootP (storage.openLimit cfg)) D0
      (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir) (Q := Q) $$ HmS Hpr0 Hinv Hpd0 Hmt0a Hck0 HlateW HIr HQ
    ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
    · rw [hγci, hγreg, hγdn]; iexact HisCI
    ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
    · rw [hγci]; iexact Hrt
    ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
    · iPkgInit
    ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
    · iPkgInit
    ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
      (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir) (Q := Q)
      (hQ := hQm)
      $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
    -- (T3-open lead 4) the caller's certificate contract (`bootOpenLaw`) at the opener's names: the hooks' contract at
    -- `Pr`, an existential `Hk`, the certificate wand lending the lock floor's authority, `Pr`'s seeding
    iunfold bootOpenLaw at HolL
    imod HolL $$ %γ0 %π0 %gx %bh %cil %cfg.Logger' [] Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCI0 Htp Hinv Hhooks
      with ⟨%Hk, %hHk, #HhkR, #Hcert, #Hseed⟩
    · ipureintro; exact hm0
    -- `storage.OpenBackend(cfg, beHooks)`: (hNS H7, N4) the file input's data `D0`, in the mode `mf`
    wp_apply (hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D0
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (fun γ => iprop(snapOpenK cl γ0 π0 (bootP (storage.openLimit cfg)) D0 Ir Q γ ∗
          ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
            backend.isBackend γ (bootP (storage.openLimit cfg)) W
              (batchLockInv (γ0.withPh (futPhys π0 γ)) (metaTMR cl (futPhys π0 γ) γ (bootP (storage.openLimit cfg)) Ir' Q'))
              b (Pr (γ0.withPh (futPhys π0 γ))) -∗
            metaSlot γ (bootP (storage.openLimit cfg)) b -∗
            applyMetaAt (γ0.withPh (futPhys π0 γ)) γ (bootP (storage.openLimit cfg)) b (interface.mkOk (go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)))
        mf Qc0 Qo0
        (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk) $$ [Hfx Hlc1 HnewF Hcreate Hfg Hq0 HlsP]
      as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
    · isplitl [Hfx Hlc1 HnewF]
      · iapply HnewF $$ Hfx Hlc1
      iunfold storage.openPreR
      iframe Hfg HhkR Hvoff Hzlg
      isplitr
      · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
      iintro %i0 %γ ⟨Hhk, Hhkc, Hbf⟩
      -- the certificate, the floor's authority lent and returned
      imod Hcert $$ %i0 %γ Hq0 with ⟨Hq0, Hic⟩
      -- the meta reads at the open's `Pr` (`metaSnap.rows` at the caller's `Pr`), taken while the fresh names are held
      ihave #HesPkg5 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #HmSP := bootstrapBackend.metaSnap.rowsAt hMS cl γ0 hγrd Lk (Pr (γ0.withPh (futPhys π0 γ))) $$ [$Hinv $HesPkg5]
      icases HmSP $$ %(futPhys π0 γ) %γ %(bootP (storage.openLimit cfg)) %D0 [] Hhk Hbf with ⟨Hhk, Hbf, HmW⟩
      · ipureintro; exact ⟨hciK, hm0, hr0, rfl, rfl, rfl⟩
      -- (D67 step 2c) the client's half of the committed hook keys to the protocol, its law back
      imod Hcreate $$ Hq0 %γ [Hhk Hhkc Hbf] with ⟨HW, HPk, HK, Hhl⟩
      · iframe Hhk Hhkc Hbf
      ihave HPr := Hseed $$ %γ [HlsP]
      · iExactEq HlsP; rfl
      imodintro
      iframe HW HPk Hic HPr Hhl
      try dsimp only
      iframe HK HmW
    (try wp_auto)
    iunfold backend.newPostKM at Hnew
    icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
    ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ _ _ $$ HnBS
    icases HnK with ⟨HnK, HmetaN⟩
    iunfold snapOpenK at HnK
    icases HnK with ⟨HnCls, HnCk, -, %jf, %γcf, Htcf, #Hidxf⟩
    -- (fsdir, 2026-12-09, the fork's ffcd2bf) `if !beExist { syncBackendDir(cfg) }`: the backend's directory synced
    -- over the open's output; no error, so `err` stays `nil` (`!beE` named `nb`, so that `wp_join`'s
    -- `wp_if_destruct` splits on it). (#92 item 8, 2026-12-10) The caller's sync law (`bootSyncLaw`) exports the
    -- sync's `osCommitLb` (`wp_syncBackendDir_outL`): the output's frame is `Qs0` when the open created the file,
    -- `Qo0` when it existed (`bootQoS beE`).
    generalize hnb : (!beE) = nb
    wp_join iprop("Hpath" ∷ storage.openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
        (fun _ => mvcc.api.mvccW gx)
        (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        cfg.UnsafeNoFsync' (bootQoS beE Qo0 Qs0) io mf (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk ∗
        "err" ∷ err_ptr ↦ GoInterface.nil)
      with [Hpath Hlaw err] as ⟨Hpath, err⟩
    · -- `beExist`: no sync, the open's frame
      have hbe : beE = true := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
      subst hbe
      iframe err
      have hq : bootQoS true Qo0 Qs0 = Qo0 := by funext x; rfl
      rw [hq]
      iexact Hpath
    · -- `!beExist`: the sync, the synced frame
      have hbe : beE = false := by cases beE <;> simp only [Bool.not_true, Bool.not_false] at hnb ⊢ <;> cases hnb
      subst hbe
      wp_apply (wp_syncBackendDir_outL hSBD cfg hdd) $$ [$Hpkg $Hpath $Hlaw] as Hpath
      (try wp_auto)
      wp_join_done
    -- `ci.SetBackend(be)`: the protocol moves to the boot backend's names
    let π' := futPhys π0 γB
    -- (bootstrap restart S4-A) a boot swap: the placeholder's batch-lock mirror half (it never had a lock)
    -- makes it dead
    ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
    · iunfold lsOwn; iexact Hls0
    wp_apply (wp_ci_swapBoot hSB γ0 cil ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, W64 0, W64 0, false⟩ π' jf γcf
        GoInterface.nil (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl
        ⟨by simp [ciEff, π', π0], by simp [ciEff, π', π0]⟩ (by simp [ciEff, hγm0, π', π0])
        (by first | rfl | simp [π', π0]) (Lk := Lk))
      $$ [Hst Hown Hrt0 Hmt0b Hwr0 Hls' Htcf Hbtok HmtP] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0⟩
    · iframe HisCI0 Hinv Hst Hown Hrt0 Hwr0 Hls' Htcf Hidxf Hbtok HmtP
      iexact Hmt0b
    (try wp_auto)
    -- the boot backend's payment rights, back from the futures: `bootLeft N`, the session's
    -- write-back, `Finalize`'s, the open token
    iunfold futStash at Hfs
    icases Hfs with ⟨Hnwb, Hnop⟩
    ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
    · iunfold backend.bOpen; iframe Hnop HnCls
    icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
    have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
    icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
    icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
    icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
    -- `schema.CreateMetaBucket(be.BatchTx())`
    wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ _ b) $$ [$Hbpkg $HnB] as %t #Ht
    wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ _ b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
      $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
    · iunfold backend.wbTok; iexact Hwb1
    (try wp_auto)
    -- `if cfg.BootstrapDefragThresholdMegabytes != 0`: not taken (`bootCfgOk`)
    have hdf := hcfg.2.2.2.1
    wp_if_destruct
    rotate_left
    · exact absurd hdf Hif
    -- `cfg.Logger.Info("restore consistentIndex", zap.Uint64("index", ci.ConsistentIndex()))`: the
    -- index loaded from the fresh backend's meta reads, `0`
    -- (2026-11-29, the meta-read fix) the load's reader slot, borrowed for the call and given back: a
    -- slot of the constructor's and a share of the stock's (the open token whole, then split)
    ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
    · iframe HoA HoB
    rw [Qp.half_add_half]
    icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
    have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
    icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
    icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
    ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
    · iunfold metaSlot; iframe HrdM HoM
    ihave HmB := HmetaN $$ HnB Hsl
    wp_apply (wp_ci_getAt (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) (γ0.withPh π') cil γB
        (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, W64 0, W64 0, false⟩ rfl (Lk := Lk)
        (M := bootTok γ0) (hM := lkMoveK_boot (γ0.withPh π') Lk))
      $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
    · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
      isplitr
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      -- (keepfix-d) the fresh backend's index is 0
      ileft; ipureintro; intro _; simp [π', π0]
    -- (bootstrap restart S4-A) the boot ends
    imod boot_end (Rw := TRow.triv) γ0 (Lk := Lk) $$ Hinv Hbtok with #HbtEnd
    ihave #HbtEnd : bootEnded (GF := GF) (γ0.withPh π') $$ []
    · rw [show bootEnded (GF := GF) (γ0.withPh π') = bootEnded γ0 from rfl]; iexact HbtEnd
    ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    wp_apply hU64 as %f0 -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    have hsl : stLoaded (γ0.withPh π') ⟨W64 0, W64 0, W64 0, false⟩ =
        ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ := by
      simp [stLoaded, π', π0]
    rw [hsl]
    iunfold applyMetaAt at HmB
    icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
    -- `if beExist`
    wp_if_destruct
    · (try wp_auto)
      -- `beExist` false: the borrowed slot back, the meta reads kept (persistent)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨HrdM, HoM⟩
      ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
      · iframe HnRd HrdM
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
        bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexists _, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
      iframe «$r0»
      isplitr
      · ipureintro
        exact ⟨rfl, ⟨bkPreImage_metaIs hpre, bkPreImage_rk hpre,
          mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dget hpre]; rfl), fun n _ => bkPreImage_lookup hpre n,
          bkPreImage_lookup hpre _⟩, hbeE⟩
      isplitr
      · ipureintro; exact hHk
      ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
        (W := fun _ => mvcc.api.mvccW gx)
        (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
        (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
        (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
        (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
        (Pk' := fun γB' => batchLockInv (γ0.withPh π')
          (metaTMR cl (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
        (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
      isplitl [Hst Happ Hown Hrt HwReg Hpath]
      · iunfold bootBackendRows
        iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
        isplitr
        · ipureintro; rfl
        isplitr
        · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
        isplitr
        · iexists cfg.Logger'; iexact Hbh
        -- (2026-11-29, the meta-read fix) the meta reads at a slot the caller pays, from the open's
        -- `isMetaBackend` (persistent) at the boot backend's names, which the protocol's carry
        isplitr
        · iintro Hsl
          iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
          iunfold applyMetaAt
          isplitr
          · ipureintro; exact Hbq
          isplitl [Hsl]
          · iExactEq Hsl; rfl
          iexact Hmeta
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
        isplitr
        · iexact HmS
        ipureintro
        exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
          hclP'⟩
      isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
      · iunfold bootBackendNewM
        isplitr [HnCk]
        rotate_left
        · rw [bootKB_P_eq]
          iExactEq HnCk
          rfl
        iunfold backend.newPostKM
        -- `rw`, not `simp only`: `bootKB_P_eq` is `rfl`, so `simp` would rewrite without a proof and
        -- leave the kernel a definitional check under `[∗list] _ ∈ List.replicate rdSlotsN ()`, which it
        -- did by unfolding the `2 ^ 30`-element list (2026-11-24: a timeout, then 175 GB at no bound)
        rw [bootKB_P_eq]
        iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
        iunfold bootLeft
        iframe HwbL HoAB
      iunfold backend.wbTok
      iframe Hwb2 Hlc2

    · -- (hNS H7, N4) the file input held data: `Validate` as on a restart
      -- `beExist`: `be.Size()`, `be.SizeInUse()`, the log line (no effect)
      ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) b _ $$ HnB
      wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
      wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) _ b) $$ [$Hbpkg $HnB] as %s2 -
      (try wp_auto)
      wp_apply hI64 as %f1 -
      wp_apply hHB as %str1 -
      wp_apply hStr as %f2 -
      wp_apply hI64 as %f3 -
      wp_apply hHB as %str2 -
      wp_apply hStr as %f4 -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %fsl2 -
      wp_auto
      wp_apply hInfo
      · iexact Hzlg
      (try wp_auto)
      -- `schema.Validate(cfg.Logger, be.ReadTx())`: the meta reads at the pure view of the loaded pair
      -- (`bootMetaAt_gate`), the reader slot and the apply thread lent to the reader
      ihave #HinvA : inv applyN (consInv (GF := GF) (γ0.withPh π') TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      ihave Hst : applyThread (GF := GF) (γ0.withPh π') ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ $$ [Hst]
      · iexact Hst
      ihave #HmV := bootMetaAt_gate (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _
          ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
      · iunfold bootMetaAt
        isplitr
        · ipureintro; first | rfl | exact Hbq
        iexact Hmeta
      iunfold isMetaBackend at HmV
      icases HmV with ⟨%bi, %Hbi, #HRTx⟩
      cases Hbi
      wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
      wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γ0.withPh π').m0)
          iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
            applyThread (γ0.withPh π') ⟨(γ0.withPh π').m0.1, (γ0.withPh π').m0.1, W64 0, false⟩))
        $$ [$Hschpkg $Hzlg $Hrtx $Hsl $Hst] as %ev ⟨Hsl, Hst⟩
      · iapply pureMeta_viewOpen
      (try wp_auto)
      cases ev with
      | ok ei =>
        -- the error: logged, returned, the deferred `be.Close()` (at the open's mode tag)
        (try wp_auto)
        wp_apply hZE as %fe -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl3 -
        wp_auto
        wp_apply hErr
        · iexact Hzlg
        (try wp_auto)
        iunfold metaSlot at Hsl
        icases Hsl with ⟨-, HoM⟩
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg)) (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) b
        wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) (batchLockInv (γ0.withPh π') (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB))) iprop(True) _ _ b iprop(True) iprop(True) (mf.at io).tagOf) $$ [Hop1] as %ec2 -
        · iframe HnBS HnSC Hop1 Hcr2
        (try wp_auto)
        iapply HΦ
        ileft
        ipureintro
        refine ⟨?_, ?_⟩
        · intro h; cases h
        · first | exact hbeE.2 rfl | exact hbeE.2 Hif | (cases beE <;> simp_all)
      | nil =>
        (try wp_auto)
        -- `Validate` passed: the slot back, the meta reads kept (persistent)
        iunfold metaSlot at Hsl
        icases Hsl with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright
        isplitr
        · ipureintro; rfl
        iexists _, γ0.withPh π', cil, bootKB γB b gx (storage.openLimit cfg), D0, io, Hk
        iframe «$r0»
        isplitr
        · ipureintro
          exact ⟨rfl, ⟨bkPreImage_metaIs hpre, bkPreImage_rk hpre,
            mvcc.keyView_of_dget hbr' (fun k => by rw [bkPreImage_dget hpre]; rfl), fun n _ => bkPreImage_lookup hpre n,
            bkPreImage_lookup hpre _⟩, hbeE⟩
        isplitr
        · ipureintro; exact hHk
        ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg))
          (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (Q γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P)
          (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv (γ0.withPh π')
            (metaTMR cl (γ0.withPh π').ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir γB') (Q γB')))
          (Pr' := fun _ => Pr (γ0.withPh π')) (Hk' := fun _ => Hk γB) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRows
          iframe Hst Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile
          isplitr
          · ipureintro; rfl
          isplitr
          · rw [show consInv (GF := GF) (γ0.withPh π') TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          -- (2026-11-29, the meta-read fix) the meta reads at a slot the caller pays, from the open's
          -- `isMetaBackend` (persistent) at the boot backend's names, which the protocol's carry
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at (γ0.withPh π') γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmS
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        isplitl [HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk HwbL HoAB HnCk]
        · iunfold bootBackendNewM
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk
            rfl
          iunfold backend.newPostKM
          -- `rw`, not `simp only`: `bootKB_P_eq` is `rfl`, so `simp` would rewrite without a proof and
          -- leave the kernel a definitional check under `[∗list] _ ∈ List.replicate rdSlotsN ()`, which it
          -- did by unfolding the `2 ^ 30`-element list (2026-11-24: a timeout, then 175 GB at no bound)
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft
          iframe HwbL HoAB
        iunfold backend.wbTok
        iframe Hwb2 Hlc2

set_option maxRecDepth 100000 in
theorem bootstrapBackend.wp_proof
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.law (GF := GF))
    (hRT0 : bootstrapBackend.metaRT0.law (GF := GF))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hRS : recoverSnapshot.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg haveWAL rp N cl Lk Ir rd Q Pr HkOk Fx mf D0 Qc0 Qo0 Qs0 xb hdd hcfg hN hdbo hQm hEx
  rcases haveWAL with _ | _ <;> rcases rp with _ | ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩
  · have hs := bootstrapBackend.wp_proofFirstExist rd hBP hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64
      hOn hSave hPut hUR hID hName hSafe hWA (bootstrapBackend.metaSnap.lawAt_of_law hMS rd) hSize hSIU hHB hI64 hStr hVal hErr hZE hClose hSBD
      cfg N cl Lk Ir Q Pr HkOk Fx mf D0 Qc0 Qo0 Qs0 xb hdd hcfg hN hdbo hQm (hEx rfl)
    dsimp only
    iintro %Φ ⟨H1, H2, H3, H4, H5, ⟨Hp, Hfx, Hnf, Hol, HQ, Hsl⟩, HLB, HIr⟩ HΦ
    wp_apply hs $$ [H1 H2 H3 H4 H5 Hp Hfx Hnf Hol HQ Hsl HLB HIr] as %bkl %err Hr
    · iframe H1 H2 H3 H4 H5 Hp Hfx Hol HQ Hsl HLB HIr
      iintro Hf -
      iapply Hnf $$ Hf
    iapply HΦ
    icases Hr with (%hx | ⟨%herr, %bk, %γA, %cil, %d, %D, %i0, %Hk, Hbk, %hp, Hhk, Hrows, Hnew, Hwb, -⟩)
    · ileft; ipureintro; exact hx
    iright
    isplitr
    · ipureintro; exact herr
    iexists bk, γA, cil, d, D, i0, Hk
    iframe Hbk Hhk Hrows Hnew Hwb
    ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · dsimp only
    wp_start as ⟨-, -, -, -, Hf, -, -⟩
    iexfalso; iexact Hf
  · dsimp only
    wp_start as ⟨-, -, -, -, Hf, -, -⟩
    iexfalso; iexact Hf
  · -- the restart (`haveWAL = true`): `bootstrapBackend.wp_proofRestartAt`'s instance at the files not torn (S6)
    dsimp only
    iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, ⟨%hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, HQ⟩, HLB, HIr⟩ HΦ
    wp_apply (bootstrapBackend.wp_proofRestartAt true walFilesR (fun _ => iprop(True)) (fun _ => iprop(False)) rd
        hBP hExF hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut hUR hID hName hSafe hWA
        (bootstrapBackend.metaSnap.lawAt_of_law hMS rd) hRT0 hExH hRS
        hSize hSIU hHB hI64 hStr hVal hErr hZE hClose hSBD
        cfg N cl a id cid σ Hs qp D m0 Ds ms R' iprop(True) Lk Ir Q hdd hcfg hN hdbo (fun h => nomatch h) hQm)
      $$ [Hfg Hfile Hfiles Harea HRS HLB HIr HQ] as %bkl %err Hr
    · iframe Hfg Hfile Hfiles Harea HRS HLB HIr HQ; try iframe #
      isplitr
      · ipureintro; exact hprem
      isplitr
      · iintro !>; itrivial
      iintro %j %hj Hf; iexfalso; iexact Hf
    iapply HΦ
    icases Hr with (Hr | ⟨%Herr, Harea, Hfiles, -, Hr⟩ | ⟨%hto, -⟩)
    · ileft; iexact Hr
    · iright; iframe Harea Hfiles Hr; ipureintro; exact Herr
    all_goals first | exact hto.elim | exact absurd hto.2 (by decide) | simp at hto


/-- (2026-12-28) **`bootstrapBackend`'s restart arm at the files not torn and the read mode `true`**
(`bootstrapBackend.specRestartR`): `wp_proofRestartAt`'s instance over the read law at `true`. -/
theorem bootstrapBackend.wp_proofRestartR
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) true)
    (hRT0 : bootstrapBackend.metaRT0.law (GF := GF))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hRS : recoverSnapshot.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartR (GF := GF) (hG := hG) :=
  bootstrapBackend.wp_proofRestartAt true walFilesR (fun _ => iprop(True)) (fun _ => iprop(False)) true
    hBP hExF hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut hUR hID hName hSafe hWA hMS hRT0 hExH hRS
    hSize hSIU hHB hI64 hStr hVal hErr hZE hClose hSBD

/-- (bootstrap restart S6, 2026-12-03, P1) **`bootstrapBackend`'s restart arm on the crash contract's files, maybe torn**
(`bootstrapBackend.specRestartT`): `wp_proofRestartAt`'s instance over `recoverSnapshot.specT`. -/
theorem bootstrapBackend.wp_proofRestartT
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.law (GF := GF))
    (hRT0 : bootstrapBackend.metaRT0.law (GF := GF))
    (hExH : bootstrapBackend.existHolds.law (GF := GF) (hG := hG))
    (hRS : recoverSnapshot.specT (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartT (GF := GF) (hG := hG) := by
  intro γd img Rm rd
  exact bootstrapBackend.wp_proofRestartAt false walFilesRT
    (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) rd
    hBP hExF hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut hUR hID hName hSafe hWA
    (bootstrapBackend.metaSnap.lawAt_of_law hMS rd) hRT0 hExH
    (hRS γd img Rm) hSize hSIU hHB hI64 hStr hVal hErr hZE hClose hSBD

/-! ### `bootstrapBackend`'s restart arm at caller's `(Pr, Hk)` and without `nt = false → D ≠ ∅` (Track (ii), 2026-12-13) -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- (I-B, I-L, Track (ii), 2026-12-13) **`bootstrapBackend`'s restart arm at caller's `(Pr, Hk)` (`bootOpenLawR` /
`bootOpenLawRF`) and without `nt = false → D ≠ ∅`**, proved over `recoverSnapshot.specAtMPr` and `OpenBackend.spec`
at `openPreR`. -/
theorem bootstrapBackend.wp_proofRestartAtMPr (nt : Bool)
    (Fw : IProp GF → WalA GF → w64 → w64 → StorContents → WalHist → IProp GF)
    (FwT : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) (rd : Bool)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) rd)
    (hRT0 : bootstrapBackend.metaRT0.law (GF := GF))
    (hRS : recoverSnapshot.specAtMPr (GF := GF) (hG := hG) nt Fw FwT Ph Tk)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAtMPr (GF := GF) (hG := hG) nt Fw FwT Ph Tk rd := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir Q Pr HkOk Fx md0 ik Qu0 Qc0 Qs Kp c1 s1 F c2 s2 bmJ QuJ
    QcJ QrJ hdd hcfg hN hdbo hnt hfr1 hfr hQm hExH
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, #Htp, %hprem, Hfile, HnewF, #HolL0, #HolLN, #Hstop, HKp, #HrecL, #Hpr0, Hfiles,
    #HFws, #HFwc, Harea, HRS, #HRSp, #Hph, HRk, Htw, HLB, HIr, HQ⟩
  obtain ⟨hadir, hadne, hia, hca, hpf, hsok, ⟨hm0, hsv0⟩, hms, hDs⟩ := hprem
  obtain ⟨Ir0, hIr0d⟩ : ∃ Ir0 : backend.BNames → IProp GF,
      Ir0 = if uint.Z m0.1 < uint.Z σ.base.index' then fun _ => iprop(True) else Ir := ⟨_, rfl⟩
  obtain ⟨IrN, hIrNd⟩ : ∃ IrN : backend.BNames → IProp GF,
      IrN = if uint.Z m0.1 < uint.Z σ.base.index' then Ir else fun _ => iprop(True) := ⟨_, rfl⟩
  have hIr0 : ¬ uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = Ir := fun h => by rw [hIr0d, ite_eq_right h]
  have hIrN : uint.Z m0.1 < uint.Z σ.base.index' → IrN = Ir := fun h => by rw [hIrNd, ite_eq_left h]
  have hIr0t : uint.Z m0.1 < uint.Z σ.base.index' → Ir0 = fun _ => iprop(True) := fun h => by rw [hIr0d, ite_eq_left h]
  have hIrNt : ¬ uint.Z m0.1 < uint.Z σ.base.index' → IrN = fun _ => iprop(True) := fun h => by rw [hIrNd, ite_eq_right h]
  ihave ⟨HIr0, HIrN⟩ : iprop((∀ γB : backend.BNames, Ir0 γB) ∗ (∀ γB : backend.BNames, IrN γB)) $$ [HIr]
  · by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hIr0t h, hIrN h]
      iframe HIr
      iintro %_; itrivial
    · rw [hIr0 h, hIrNt h]
      iframe HIr
      iintro %_; itrivial
  obtain ⟨Q0, hQ0d⟩ : ∃ Q0 : backend.BNames → w64 → IProp GF,
      Q0 = if uint.Z m0.1 < uint.Z σ.base.index' then fun _ _ => iprop(True) else Q := ⟨_, rfl⟩
  obtain ⟨QN, hQNd⟩ : ∃ QN : backend.BNames → w64 → IProp GF,
      QN = if uint.Z m0.1 < uint.Z σ.base.index' then Q else fun _ _ => iprop(True) := ⟨_, rfl⟩
  have hQ0 : ¬ uint.Z m0.1 < uint.Z σ.base.index' → Q0 = Q := fun h => by rw [hQ0d, ite_eq_right h]
  have hQN : uint.Z m0.1 < uint.Z σ.base.index' → QN = Q := fun h => by rw [hQNd, ite_eq_left h]
  have hQ0t : uint.Z m0.1 < uint.Z σ.base.index' → Q0 = fun _ _ => iprop(True) := fun h => by rw [hQ0d, ite_eq_left h]
  have hQNt : ¬ uint.Z m0.1 < uint.Z σ.base.index' → QN = fun _ _ => iprop(True) := fun h => by rw [hQNd, ite_eq_right h]
  have hQ0m : bootQMono Q0 := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQ0t h]; exact bootQMono_true
    · rw [hQ0 h]; exact hQm
  have hQNm : bootQMono QN := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQN h]; exact hQm
    · rw [hQNt h]; exact bootQMono_true
  ihave ⟨HQ0, HQN⟩ : iprop((∀ γB : backend.BNames, Q0 γB m0.1) ∗ (∀ γB : backend.BNames, QN γB ms.1)) $$ [HQ]
  · by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQ0t h, hQN h]
      isplitr
      · iintro %_; itrivial
      have hidx : (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1) = ms.1 := ite_eq_left h
      rw [hidx]
      iexact HQ
    · rw [hQ0 h, hQNt h]
      isplitl [HQ]
      · have hidx : (if uint.Z m0.1 < uint.Z σ.base.index' then ms.1 else m0.1) = m0.1 := ite_eq_right h
        rw [hidx]
        iexact HQ
      · iintro %_; itrivial
  ihave HIrN : iprop((∀ γB : backend.BNames, IrN γB) ∗ (∀ γB : backend.BNames, QN γB ms.1)) $$ [HIrN HQN]
  · iframe HIrN HQN
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hExH $$ [$Hfupkg $Hfile] as %beE ⟨Hfile, %hbeE⟩
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  imod (mono_list_own_alloc (GF := GF) ([] : List ApplyPhys)) with ⟨%greg, Hreg0, -⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%gdn, Hdn0, -⟩
  wp_apply (hNCI GoInterface.nil (srvCIP cl greg gdn)) $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  imod (ghostVar_alloc (GF := GF) (W64 0)) with ⟨%γmt0, Hmt0⟩
  imod (ghostVar_alloc (GF := GF) m0.1) with ⟨%γmtB, HmtB⟩
  icases ghostVar_halves γmtB _ $$ HmtB with ⟨HmtBa, HmtBb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwr0, Hwr0⟩
  imod (token_alloc (GF := GF)) with ⟨%γpd0, Hpd0⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) D)) with ⟨%γck0, HckB⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat m0.1)) with ⟨%γls0, Hls0, Hls0P⟩
  imod (srvLockQ_alloc (GF := GF) m0.1) with ⟨%γq0, Hq0, -⟩
  imod consInv_alloc (GF := GF) γci greg gdn (W64 0, W64 0) γmt0 γmt0 γmt0 ⊤ (Lk := Lk) (rd := rd) $$ Hidx Hreg0 Hdn0 HLB
    with ⟨%γ0, %Hγ0, #Hinv, Hst, HmtP, -, -, Hbtok⟩
  obtain ⟨hγci, hγm0, -, hγreg, hγdn, hγrd⟩ := Hγ0
  let π0 : ApplyPhys := ⟨γmtB, γwr0, γpd0, m0, γmtB, γmtB, γmtB, metaRaftTermOf D, γck0, γls0, γq0, γmtB, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  imod hWA with ⟨%gx, HwReg, HlateW⟩
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨hbr, hciK, hhP, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ :=
    bootKB_P (Classical.ofNonempty) null gx (storage.openLimit cfg) hlim0 hlim1
  ihave #HmS0 : iprop(□ ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γ0.withPh π) (metaTMR cl π γB P Ir' Q')) b
          (Pr (γ0.withPh (futPhys π0 γB))) -∗
        metaSlot γB P b -∗
        applyMetaAt (γ0.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) $$ []
  · iintro !> %π %γB %P %D %hc Hhk Hbf
    ihave #HesPkgR1 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAt hMS cl γ0 hγrd Lk (Pr (γ0.withPh (futPhys π0 γB))) $$ [$Hinv $HesPkgR1]
    iapply HmSP $$ %π %γB %P %D %hc Hhk Hbf
  have hr0 : metaRaftTermOf D = π0.rk0 := rfl
  ihave Hcreate := snap_createR (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γ0 π0 (bootP (storage.openLimit cfg)) D
    (mvcc.api.mvccW gx) hm0 hr0 hciK (Lk := Lk) (Ir := Ir0) (Q := Q0)
    (Pr := fun γB => Pr (γ0.withPh (futPhys π0 γB))) $$ HmS0 Hpr0 Hinv Hpd0 HmtBa HckB HlateW HIr0 HQ0
  ihave #HisCI0 : isCI cil γ0.ci (srvCIP cl γ0.reg γ0.dn) $$ []
  · rw [hγci, hγreg, hγdn]; iexact HisCI
  ihave Hrt0 : ciRaftTerm (GF := GF) γ0.ci (W64 0) $$ [Hrt]
  · rw [hγci]; iexact Hrt
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hhooks := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γ0 π0 cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := Ir0) (Q := Q0)
    (hQ := hQ0m)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI0 $Htp $Hinv]
  -- first open's `bootOpenLawR`
  ihave #HolL0' : bootOpenLawR cl (bootP (storage.openLimit cfg)) md0 D Lk Ir0 Q0 Pr HkOk $$ []
  · rw [hIr0d, hQ0d]; iexact HolL0
  iunfold bootOpenLawR at HolL0'
  imod HolL0' $$ %γ0 %π0 %gx %bh %cil %cfg.Logger' [] Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCI0 Htp Hinv Hhooks
    with ⟨%Hk0, %hHk0, #HhkR0, #Hcert0, #Hseed0⟩
  · ipureintro; exact hm0
  -- `storage.OpenBackend(cfg, beHooks)` at `Pr` and `Hk0`
  wp_apply (hOB cfg (storage.hooksIface bh) (bootP (storage.openLimit cfg)) D
      (fun _ => mvcc.api.mvccW gx)
      (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
        (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
      (snapOpenKR cl γ0 π0 (bootP (storage.openLimit cfg)) D Ir0 Q0 (fun γB => Pr (γ0.withPh (futPhys π0 γB))))
      md0 Qu0 (fun x => iprop(⌜x.2 = ik⌝ ∗ Qc0))
      (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk0)
      $$ [Hfile HnewF Hcreate Hq0 Hls0P]
    as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfile HnewF]
    · iapply HnewF $$ Hfile
    iunfold storage.openPreR
    iframe Hfg HhkR0 Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhc, Hbf⟩
    imod Hcert0 $$ %i0 %γ Hq0 with ⟨Hq0, Hic0⟩
    imod Hcreate $$ Hq0 %γ [Hhk Hhc Hbf] with ⟨HW, HPk, HK, Hlaw⟩
    · iframe Hhk Hhc Hbf
    ihave HPr0 := Hseed0 $$ %γ [Hls0P]
    · iExactEq Hls0P; rfl
    imodintro
    iframe HW HPk HK Hic0 HPr0 Hlaw
  (try wp_auto)
  icases openOutM_pin $$ Hpath with ⟨%htag, Hpath⟩
  rw [htag]
  iunfold backend.newPostKM at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, HnRd, HnDl, HnFk, HnSr, HnTok, HnOk⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ b (Pr (γ0.withPh (futPhys π0 γB))) $$ HnBS
  iunfold snapOpenKR at HnK
  icases HnK with ⟨HnCls, HnCk, HmetaN, %jf, %γcf, Htcf, #Hidxf⟩
  generalize hnb : (!beE) = nb
  wp_join with [Hpath err]
  · wp_apply (wp_syncBackendDir_out hSBD cfg hdd) $$ [$Hpkg $Hpath] as Hpath
    (try wp_auto)
    wp_join_done
  let π' := futPhys π0 γB
  have hok : stOk (γ0.withPh π') ⟨W64 0, m0.1, W64 0, false⟩ := by
    refine ⟨?_, ?_⟩ <;> simp only [ciEff, ↓reduceIte] <;> word
  have hle : uint.Z (ciEff γ0 (W64 0)) ≤ uint.Z π'.m0.1 := by
    simp only [ciEff, ↓reduceIte, hγm0]; word
  ihave Hls' : lsOwn (GF := GF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  wp_apply (wp_ci_swapBoot hSB γ0 cil ⟨W64 0, W64 0, W64 0, false⟩ ⟨W64 0, m0.1, W64 0, false⟩ π' jf γcf
      GoInterface.nil (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b) (W64 0) (W64 0, W64 0).1 rfl rfl hok hle (by first | rfl | simp [π']) (Lk := Lk))
    $$ [Hst Hown Hrt0 HmtBb Hwr0 Hls' Htcf Hbtok HmtP] as ⟨Hst, #Hreg', Hfs, Hbtok, Hown, Hrt0⟩
  · iframe HisCI0 Hinv Hst Hown Hrt0 Hwr0 Hls' Htcf Hidxf Hbtok HmtP
    iexact HmtBb
  (try wp_auto)
  let γA := γ0.withPh π'
  ihave #HinvA : inv applyN (consInv (GF := GF) γA TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) γA TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
  ihave #HisCIA : isCI cil γA.ci (srvCIP cl γA.reg γA.dn) $$ []
  · iexact HisCI0
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  rw [show bootTok (GF := GF) γ0 = bootTok γA from rfl]
  imod boot_mint (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi⟩
  ihave Hst : applyThread (GF := GF) γA ⟨W64 0, m0.1, W64 0, false⟩ $$ [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  ihave #Hsup : iprop(⌜γA.m0.1 = W64 0⌝ ∨ □ srvCIP (GF := GF) cl γ0.reg γ0.dn γA.m0.1 γA.m0.2 (W64 0)) $$ []
  · icases Hpr0 with (%h | #h)
    · ileft; ipureintro; exact h
    · iright; imodintro
      iunfold srvCIP
      iframe h
      iright; iexact Hbi
  iunfold futStash at Hfs
  icases Hfs with ⟨Hnwb, Hnop⟩
  ihave Hnop1 : backend.bOpen (GF := GF) γB 1 $$ [Hnop HnCls]
  · iunfold backend.bOpen; iframe Hnop HnCls
  icases bOpen_halves γB 1 $$ Hnop1 with ⟨HoA, HoB⟩
  have hwb : N + 7 + 1 + 1 ≤ backend.wbInit := by unfold bootWB at hN; omega
  icases toks_take γB.wb backend.wbInit (N + 7) (by omega) $$ Hnwb with ⟨Hnwb, HwbL⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take γB.wb _ 1 (by omega) $$ Hnwb with ⟨-, Hwb2⟩
  wp_apply (hBT γB (bootP (storage.openLimit cfg)) _ _ (Pr (γ0.withPh (futPhys π0 γB))) b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB γB (bootP (storage.openLimit cfg)) _ _ (Pr (γ0.withPh (futPhys π0 γB))) b t (1 : Qp).half hciK.1 hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨HnRd, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  ihave HmB := HmetaN $$ HnB Hsl
  wp_apply (wp_ci_getAt (Rw := TRow.triv) hCIg (srvCIP cl γ0.reg γ0.dn) γA cil γB
      (bootP (storage.openLimit cfg)) b _ (W64 0) ⟨W64 0, m0.1, W64 0, false⟩ rfl (Lk := Lk) (M := bootTok γA)
      (hM := lkMoveK_boot γA Lk))
    $$ [Hst Hown HmB Hrt0 Hbtok] as ⟨Hst, Hown, HmB, Hrt, Hbtok⟩
  · iframe Hst Hown HmB Hrt0 Hbtok; isplitr; · iexact HisCI0
    isplitr
    · iexact HinvA
    icases Hsup with (%h | #h)
    · ileft; ipureintro; intro _; exact h
    · iright; iexact h
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  have hsl : stLoaded γA ⟨W64 0, m0.1, W64 0, false⟩ = ⟨m0.1, m0.1, W64 0, false⟩ := by
    simp [stLoaded, γA, π', π0]
  rw [hsl]
  iunfold applyMetaAt at HmB
  icases HmB with ⟨%Hbq, Hsl, #Hmeta⟩
  -- base recovery's physical names
  imod (ghostVar_alloc (GF := GF) ms.1) with ⟨%γmtN, HmtN⟩
  icases ghostVar_halves γmtN _ $$ HmtN with ⟨HmtNa, HmtNb⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrN, HwrN⟩
  imod (lsOwn_alloc (GF := GF) (uint.nat ms.1)) with ⟨%γlsN, HlsN0, HlsNP⟩
  imod (srvLockQ_alloc (GF := GF) ms.1) with ⟨%γqN, HqN, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γpdN, HpdN⟩
  imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) Ds)) with ⟨%γckN, HckN⟩
  imod hWA with ⟨%gx2, HwReg2, HlateW2⟩
  let πN : ApplyPhys := ⟨γmtN, γwrN, γpdN, ms, γmtN, γmtN, γmtN, metaRaftTermOf Ds, γckN, γlsN, γqN, γmtN, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
  ihave HckN : iprop(dghostVar (GF := GF) γckN (DFrac.own 1) (claimOfP (bootP (storage.openLimit cfg)) Ds) ∗
      srvLockQ γqN ms.1 ∗ monoNatAuthOwn πN.ls (1 : Qp).half (uint.nat πN.m0.1)) $$ [HckN HqN HlsNP]
  · iframe HckN HqN HlsNP
  ihave HlsN : lsOwn (GF := GF) πN $$ [HlsN0]
  · iunfold lsOwn; iexact HlsN0
  ihave #HesPkgR2 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HmSA := bootstrapBackend.metaSnap.rowsAt hMS cl γA hγrd Lk $$ [$HinvA $HesPkgR2]
  -- (W68 lead 3) the RT0 observation of the opened backend, at the open (`bootstrapBackend.metaRT0.law`)
  ihave #HrtA := hRT0 γA TRow.triv Lk $$ [$HinvA $HesPkgR2]
  have hHrtAP : ciKeys (bootP (storage.openLimit cfg)) ∧ γA.ph.hkc = γB.hkc ∧ γA.ph.rs = γA.ci.rs :=
    ⟨hciK, rfl, (by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci]))⟩
  ihave #HrtA := HrtA $$ %γB %(bootP (storage.openLimit cfg)) %hHrtAP HnB
  ihave #HrtAx := HrtA
  iunfold bootMetaAtRT0 at HrtAx
  icases HrtAx with ⟨-, #HrtAx⟩
  ihave #HmSN : iprop(□ ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
      ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
      backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
      backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
      ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
        backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b
          (Pr (γA.withPh (futPhys πN γB))) -∗
        metaSlot γB P b -∗
        applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) $$ []
  · iintro !> %π %γB' %P %D %hc Hhk Hbf
    ihave #HesPkgR3 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #HmSP := bootstrapBackend.metaSnap.rowsAt hMS cl γA hγrd Lk (Pr (γA.withPh (futPhys πN γB'))) $$ [$HinvA $HesPkgR3]
    iapply HmSP $$ %π %γB' %P %D %hc Hhk Hbf
  ihave #HhooksN := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πN cil
    (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx2) bh cfg.Logger' hciK hhP (Lk := Lk) (Ir := IrN) (Q := QN)
    (hQ := hQNm)
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
  -- resolve base recovery's `bootOpenLawRF` now (on the recovery branch, where `metaIs Ds ms` holds)
  ihave HlawN : iprop(|={⊤}=> ∃ HkN : BNames → Data → IProp GF,
      ⌜uint.Z m0.1 < uint.Z σ.base.index' → HkOk HkN⌝ ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          hooksOk (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx2)
            (bootOpenPk cl γA πN (bootP (storage.openLimit cfg)) IrN QN) (storage.hooksIface bh)
            (fun γB' => Pr (γA.withPh (futPhys πN γB'))) HkN) ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          ∀ (is i0 : Fs.Ino) (γB' : BNames), srvLockQ πN.q πN.m0.1 ={⊤}=∗ srvLockQ πN.q πN.m0.1 ∗
            kbIcMR (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx2)
              (bootOpenPk cl γA πN (bootP (storage.openLimit cfg)) IrN QN)
              ((bmJ σ.base.index' Ds is).at i0) γB' Ds (Pr (γA.withPh (futPhys πN γB'))) (HkN γB')) ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          ∀ γB' : BNames, monoNatAuthOwn πN.ls (1 : Qp).half (uint.nat πN.m0.1) -∗
            Pr (γA.withPh (futPhys πN γB')) (rbData (bootP (storage.openLimit cfg)) Ds))) $$ []
  · by_cases hltR : uint.Z m0.1 < uint.Z σ.base.index'
    · ihave #HolLN' := HolLN $$ %hltR
      iunfold bootOpenLawRF at HolLN'
      ihave #HhooksN' : hooksOk (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx2)
          (bootOpenPk cl γA πN (bootP (storage.openLimit cfg)) Ir Q) (storage.hooksIface bh) $$ []
      · rw [← hIrN hltR, ← hQN hltR]; iexact HhooksN
      imod HolLN' $$ %γA %πN %gx2 %bh %cil %cfg.Logger' %((hDs hltR).1) Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCIA Htp HinvA HhooksN'
        with ⟨%HkN, %hHkN, #HhkRN, #HcertN, #HseedN⟩
      imodintro
      iexists HkN
      isplitr
      · ipureintro; intro _; exact hHkN
      isplitr
      · iintro !> %_; rw [hIrN hltR, hQN hltR]; iexact HhkRN
      isplitr
      · iintro !> %_ %is %i0 %γB' Hq
        rw [hIrN hltR, hQN hltR]
        iapply HcertN $$ %is %i0 %γB' Hq
      · iintro !> %_ %γB' Hls
        iapply HseedN $$ %γB' Hls
    · imodintro
      iexists (fun _ _ => iprop(True))
      isplitr
      · ipureintro; intro h; exact absurd h hltR
      isplitr
      · iintro !> %h; exfalso; exact hltR h
      isplitr
      · iintro !> %h; exfalso; exact hltR h
      · iintro !> %h; exfalso; exact hltR h
  imod HlawN with ⟨%HkN, %hHkN, #HhkRN, #HcertN, #HseedN⟩
  have hws : bootWinSt γA ⟨m0.1, m0.1, W64 0, false⟩ := ⟨rfl, Or.inr rfl⟩
  have hbe : beE = false → γA.m0.1 = W64 0 := by
    intro h
    have hD := hbeE h
    have h1 := hm0.1
    rw [hD] at h1
    show m0.1 = W64 0
    rcases Classical.em (m0.1 = W64 0) with h0 | hne
    · exact h0
    · unfold encMeta at h1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at h1
      simp [backend.dget] at h1
  ihave ⟨HslE, HslN⟩ : iprop((if beE then iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗
        bootMetaAt γA γB (bootP (storage.openLimit cfg)) b (rsbBe b)) else iprop(True)) ∗
      (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b)) $$ [Hsl]
  · cases beE
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hsl
    · simp only [↓reduceIte]
      iframe Hsl
      iunfold bootMetaAt
      isplitr
      · ipureintro; exact Hbq
      iexact Hmeta
  obtain ⟨Qx, hQx1, hQx2⟩ : ∃ Qx : IProp GF, (uint.Z m0.1 < uint.Z σ.base.index' → Qx = Qs) ∧
      (¬ uint.Z m0.1 < uint.Z σ.base.index' → Qx = Qc0) := by
    by_cases h : uint.Z m0.1 < uint.Z σ.base.index'
    · exact ⟨Qs, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨Qc0, fun h' => absurd h' h, fun _ => rfl⟩
  ihave Hpath := openOutM_toQx hQx1 hQx2 $$ Hstop Hpath
  ihave ⟨#HFxa, #HFxb⟩ : iprop(□ (Fw (openFrameM md0 Qc0) a id cid σ Hs -∗ Fw (openFrameM md0 Qx) a id cid σ Hs) ∗
      □ (Fw (openFrameM md0 Qx) a id cid σ Hs -∗ Fw (openFrameM md0 Qc0) a id cid σ Hs)) $$ []
  · by_cases hr : uint.Z m0.1 < uint.Z σ.base.index'
    · rw [hQx1 hr]
      isplitl
      · imodintro; iexact HFws
      · imodintro; iexact HFwc
    · rw [hQx2 hr]
      isplitl
      · iintro !> Hf; iexact Hf
      · iintro !> Hf; iexact Hf
  ihave Hfiles := HFxa $$ Hfiles
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave Hpath := Hpath $$ Hnc
  imod Hpath with ⟨Hnc, Hpath⟩
  imodintro
  iframe Hnc
  wp_apply (hRS cfg b bh cil beE a id cid σ Hs qp (srvCIP cl γ0.reg γ0.dn) γA ⟨m0.1, m0.1, W64 0, false⟩
      (W64 0) γB (bootP (storage.openLimit cfg)) (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) iprop(True)
      (md0.at ik).tagOf
      cl πN (bootP (storage.openLimit cfg)) Ds (fun _ => mvcc.api.mvccW gx2) γB.db R' Rk
      iprop((⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
          ∃ js : Fs.Ino, snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') c1 js F R') ∗
        backend.bOpen γB (1 : Qp).half ∗
        backend.rdOpenRest γB ∗
        iprop(openOutM (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx)
          (fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) cfg.UnsafeNoFsync' (fun _ => Qx)
            ik md0 (fun γB => Pr (γ0.withPh (futPhys π0 γB))) Hk0 ∗ Kp) ∗
        ghostVar γmtN (1 : Qp).half ms.1 ∗ ghostVar γmtN (1 : Qp).half ms.1 ∗
        dghostVar γwrN (DFrac.own 1) false ∗ lsOwn πN ∗ token γpdN ∗
        (dghostVar γckN (DFrac.own 1) (claimOfP (bootP (storage.openLimit cfg)) Ds) ∗ srvLockQ γqN ms.1 ∗
          monoNatAuthOwn πN.ls (1 : Qp).half (uint.nat πN.m0.1)) ∗
        mvcc.api.mvccW gx2 ∗
        (if beE then iprop(True) else metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b) ∗
        ((∀ γB' : backend.BNames, IrN γB') ∗ (∀ γB' : backend.BNames, QN γB' ms.1)) ∗ Rk) (Lk := Lk) (Ir := IrN)
      (Qm := QN)
      (openFrameM md0 Qx) c1 s1 F c2 s2 (bmJ σ.base.index' Ds) (QuJ σ.base.index') (QcJ σ.base.index') (QrJ σ.base.index' Ds)
      (fun p D1 => bmJ p.1 D1) (fun p => QuJ p.1) (fun p => QcJ p.1)
      (fun p D1 => QrJ p.1 D1)
      (fun j D0 => ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j)
      (Pr (γ0.withPh (futPhys π0 γB))) (fun γB' => Pr (γA.withPh (futPhys πN γB'))) HkN (fun _ _ => True)
      hdd hadir hadne hia hca hpf hws hbe hsok (fun h => ⟨hadir.trans (hnt h).1, (hnt h).2⟩) hms hfr1 hfr)
    $$ [Harea Hfiles Hst Hown Hrt Hbtok HslE HRS Hoh Hop Hos Hpath HKp HmtNa HmtNb HwrN HlsN HpdN HckN HlateW2 HslN HIrN HRk Htw]
    as %sn %be' %err' ⟨Harea, Hbtok, Hr⟩
  · iframe Harea Hfiles Hst Hown Hrt Hbtok HslE HisCI0 HinvA Hzlg
    ihave HoR : backend.rdOpenRest (GF := GF) γB $$ [Hop Hos]
    · iunfold backend.rdOpenRest; iframe Hop Hos
    iframe HRS Hoh HoR Hpath HKp HmtNa HmtNb HwrN HlsN HpdN HckN HlateW2 HslN HIrN HRk
    isplitr
    · iintro !> Hbl
      iunfold batchLockInv at Hbl
      icases Hbl with ⟨%mm, Hm, -⟩
      iexists _; iexact Hm
    isplitr
    · iexact Hsup
    isplitr
    · iintro ⟨HRS, Hoh, HoR, ⟨Hpath, HKp⟩, HmtNa, HmtNb, HwrN, HlsN, HpdN, HckN, HlateW2, Hsl'', HIrN, HRk⟩
      icases openOutM_frame $$ Hpath with ⟨HQ, Hpb⟩
      iframe HQ
      iintro HQ
      ihave Hpath := Hpb $$ HQ
      iframe HRS Hoh HoR Hpath HKp HmtNa HmtNb HwrN HlsN HpdN HckN HlateW2 Hsl'' HIrN HRk
    isplitr
    · iintro %hlt Hsl' ⟨HRS, Hoh, HoR, Hpath, HmtNa, HmtNb, HwrN, HlsN, HpdN, HckN, HlateW2, Hsl'', HIrN, HRk⟩ %md %hmd
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
        · simp only [↓reduceIte]; iexact Hsl'
      iunfold metaSlot at Hslot
      icases Hslot with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ispecialize HRS $$ %hlt'
      icases HRS with ⟨%js, Hheld⟩
      ihave #HprN := HRSp $$ %hlt'
      icases HIrN with ⟨HIrN, HQN⟩
      icases HckN with ⟨HckN, HqN, HlsNP⟩
      ihave HcreateN := snap_createR (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γA πN (bootP (storage.openLimit cfg)) Ds
        (mvcc.api.mvccW gx2) (hDs hlt').1 rfl hciK (Lk := Lk) (Ir := IrN) (Q := QN)
        (Pr := fun γB' => Pr (γA.withPh (futPhys πN γB'))) $$ HmSN HprN HinvA HpdN HmtNa HckN HlateW2 HIrN HQN
      ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
        (Pr := Pr (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
      ihave #HhkRN' := HhkRN $$ %hlt'
      ihave HoP : iprop(∀ is : Fs.Ino, storage.openPreR (GF := GF) cfg (storage.hooksIface bh)
          (bootP (storage.openLimit cfg)) Ds
          (fun _ => mvcc.api.mvccW gx2)
          (fun γB' => batchLockInv (γA.withPh (futPhys πN γB'))
            (metaTMR cl (futPhys πN γB') γB' (bootP (storage.openLimit cfg)) (IrN γB') (QN γB')))
          (snapOpenKR cl γA πN (bootP (storage.openLimit cfg)) Ds IrN QN (fun γB' => Pr (γA.withPh (futPhys πN γB'))))
          (bmJ σ.base.index' Ds is) (fun γB' => Pr (γA.withPh (futPhys πN γB'))) HkN) $$ [HcreateN HqN HlsNP]
      · iintro %is
        iunfold storage.openPreR
        iframe Hfg HhkRN' Hvoff Hzlg
        isplitr
        · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf (hDs hlt').1 (hDs hlt').2, rfl, hdd⟩
        iintro %i0 %γ' ⟨Hhk, Hhc, Hbf⟩
        imod HcertN $$ %hlt' %is %i0 %γ' HqN with ⟨HqN, HicN⟩
        imod HcreateN $$ HqN %γ' [Hhk Hhc Hbf] with ⟨HW, HPk, HK, Hlaw⟩
        · iframe Hhk Hhc Hbf
        ihave HPrN := HseedN $$ %hlt' %γ' HlsNP
        imodintro
        iframe HW HPk HK HicN HPrN Hlaw
      rw [hQx1 hlt']
      icases Hpath with ⟨Hpath, HKp⟩
      ihave Hbun := HrecL $$ %γB %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx)
        %(fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
        %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx2)
        %(fun γB' => batchLockInv (γA.withPh (futPhys πN γB'))
            (metaTMR cl (futPhys πN γB') γB' (bootP (storage.openLimit cfg)) (IrN γB') (QN γB')))
        %γ0 %π0 %Hk0 %js %hlt' %hHk0 HKp Hpath
      iunfold bkRecPartsQ at Hbun
      icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
      ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πN.m0.1 -∗
          ⌜πN.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πN.m0.1 πN.m0.2 (W64 0))) $$ []
      · iintro !> #Hb
        icases HprN with (%h | #h)
        · ileft; ipureintro; exact h
        · iright; imodintro
          iunfold srvCIP
          iframe h
          iright; iexact Hb
      iunfold recSnapPreMPr
      iunfold rsbRecPreMQPr
      rw [hmd]
      iframe HmtNb HwrN HlsN Hsp HRk
      iexists (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))), iprop(True), (Hk0 γB)
      iframe HnBS HnSC Hop1 Hcr HoP
      iexists js
      iframe Hheld
      iexists J
      iframe HpQ Hcont
      iintro %D0 #Hra %ht
      iapply HrenS $$ %D0 Hra %ht
    isplitr
    · iintro !>
      iexact Hph
    isplitl
    rotate_left
    · iintro !> %j %D0 %hj ⟨Hsv, Hst⟩
      iunfold backend.bStopView at Hsv
      icases Hsv with ⟨HW, HPk, HX, Hhk, Hrb, Hfk, HR⟩
      iunfold batchLockInv at HPk
      icases HPk with ⟨%mm, Hmt, HTM, Hbl⟩
      iunfold metaTMR at HTM
      icases HTM with ⟨⟨%S, Hhk', %hmS, Hrk⟩, HIrQ⟩
      iunfold backend.hkOwn at Hhk Hhk'
      icombine Hhk Hhk' gives %hhk
      have hmD0 : metaIs D0 mm := metaIs_of_hkData hciK hhk.2.symm hmS
      iinv HinvA with >Hci Hclose
      iunfold applyThread at Hst
      icases Hst with ⟨Hs, Hcur⟩
      icases consInv_open (Rw := TRow.triv) γA Lk $$ [$Hci $Hcur] with
        ⟨Hcur, Hcur', %l, %s', %mi, %w, Hpart, Hrest, #Hir, HL⟩
      icases Hpart with (Hat | Hfz)
      rotate_left
      · iexfalso
        iapply frozen_thread_false γA s' _ mi w $$ [$Hfz $Hs]
      iunfold consInvAt at Hat
      icases Hat with ⟨Hci', Hst', Hmt', Hwr', %h1, %h2, %h3, Hfl, Htk, Hhc', %hwm'⟩
      icombine Hs Hst' gives %hs
      icombine Hmt Hmt' gives %hm
      obtain ⟨-, hs⟩ := hs
      obtain ⟨-, hm⟩ := hm
      subst hs
      try simp only at h1 h2
      have hle : uint.Z mi ≤ uint.Z γA.m0.1 := by
        by_cases hk0 : m0.1 = W64 0
        · have e := h2 hk0
          subst e
          exact Int.le_refl _
        · exact h1 hk0
      have ht : ∃ m : MetaCI, metaIs D0 m ∧ uint.Z m.1 < uint.Z j := ⟨mm, hmD0, by rw [hm]; word⟩
      imod Hclose $$ [Hcur' Hrest HL Hci' Hst' Hmt' Hwr' Hfl Htk Hhc'] with -
      · inext
        iapply consInv_close (Rw := TRow.triv) γA l (⟨m0.1, m0.1, W64 0, false⟩ : ApplyState)
          (⟨m0.1, m0.1, W64 0, false⟩ : ApplyState) mi w (Int.le_refl _) _ _ ⟨rfl, rfl⟩ Lk
        iframe Hcur' Hrest Hir HL
        ileft
        iunfold consInvAt
        iframe Hci' Hst' Hmt' Hwr' Hfl Htk Hhc'
        ipureintro
        exact ⟨h1, h2, h3, hwm'⟩
      imodintro
      isplitl [HW Hmt HIrQ Hhk Hhk' Hrk Hbl HX Hrb Hfk HR]
      · iunfold backend.bStopView
        iframe HW HX Hrb Hfk HR
        isplitr [Hhk]
        · iunfold batchLockInv
          iexists mm
          iframe Hmt Hbl
          iunfold metaTMR
          iframe HIrQ
          iexists S
          iunfold backend.hkOwn
          iframe Hhk' Hrk
          ipureintro; exact hmS
        · iunfold backend.hkOwn
          iexact Hhk
      isplitl [Hs Hcur]
      · iunfold applyThread
        iframe Hs Hcur
      ipureintro; exact ht
    -- revival wand
    iintro %p %md %hmd Hsv ⟨-, Hoh, HoR, Hpath, -, -, -, -, -, -, -, Hsl'', -, HRk⟩ Hlc Hnc
    obtain ⟨hmdI, hltm, hltb⟩ := hmd
    have hltm' : uint.Z m0.1 < uint.Z p.1 := hltm
    have hjj : uint.Z m0.1 < uint.Z p.1 ∧ uint.Z σ.base.index' < uint.Z p.1 := ⟨hltm', hltb⟩
    ihave Htk := Htw $$ %p.1 %hjj Hsv HRk Hlc Hnc
    imod Htk with ⟨Hnc, %Dj, %Rj, %c1R, %s1R, %js, %FR, %PrRev, %hfrR, Hheld, %hmJP, #HprJ, #HolLJ, Hbw⟩
    obtain ⟨hmJ, hsvJ⟩ := hmJP
    icases Hpath with ⟨Hpath, HKp⟩
    ihave Hpath := openOutM_toQs hQx1 hQx2 $$ Hstop Hpath
    ihave Hpath := Hpath $$ Hnc
    imod Hpath with ⟨Hnc, Hpath⟩
    imod (ghostVar_alloc (GF := GF) p.1) with ⟨%γmtJ, HmtJ⟩
    icases ghostVar_halves γmtJ _ $$ HmtJ with ⟨HmtJa, HmtJb⟩
    imod (dghostVar_alloc (GF := GF) false) with ⟨%γwrJ, HwrJ⟩
    imod (lsOwn_alloc (GF := GF) (uint.nat p.1)) with ⟨%γlsJ, HlsJ0, HlsJP⟩
    imod (srvLockQ_alloc (GF := GF) p.1) with ⟨%γqJ, HqJ, -⟩
    imod (token_alloc (GF := GF)) with ⟨%γpdJ, HpdJ⟩
    imod (dghostVar_alloc (GF := GF) (claimOfP (bootP (storage.openLimit cfg)) Dj)) with ⟨%γckJ, HckJ⟩
    imod hWA with ⟨%gx3, -, HlateW3⟩
    let πJ : ApplyPhys := ⟨γmtJ, γwrJ, γpdJ, (p.1, metaTermOf Dj), γmtJ, γmtJ, γmtJ, metaRaftTermOf Dj, γckJ, γlsJ, γqJ, γmtJ, default, (bootBT, 4, storage.openLimit cfg), γci.rs⟩
    ihave HlsJ : lsOwn (GF := GF) πJ $$ [HlsJ0]
    · iunfold lsOwn; iexact HlsJ0
    ihave #HmSJ : iprop(□ ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR cl π γB P Ir' Q')) b
            (PrRev (γA.withPh (futPhys πJ γB))) -∗
          metaSlot γB P b -∗
          applyMetaAt (γA.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) $$ []
    · iintro !> %π %γB' %P %D %hc Hhk Hbf
      ihave #HesPkgR4 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #HmSP := bootstrapBackend.metaSnap.rowsAt hMS cl γA hγrd Lk (PrRev (γA.withPh (futPhys πJ γB'))) $$ [$HinvA $HesPkgR4]
      iapply HmSP $$ %π %γB' %P %D %hc Hhk Hbf
    ihave #HhooksJ := hooksOk_server_fut (Rw := TRow.triv) hOn hSave hPut hUR hID hName hSafe cl γA πJ cil
      (bootP (storage.openLimit cfg)) (fun _ => mvcc.api.mvccW gx3) bh cfg.Logger' hciK hhP (Lk := Lk)
      $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCIA $Htp $HinvA]
    iunfold bootOpenLawRF at HolLJ
    imod HolLJ $$ %γA %πJ %gx3 %bh %cil %cfg.Logger' %hmJ Hspkg Hbpkg Hschpkg Hcipkg Hbh HisCIA Htp HinvA HhooksJ
      with ⟨%HkJ, -, #HhkRJ, #HcertJ, #HseedJ⟩
    ihave #HprJ' : iprop(⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl πJ.m0.1 πJ.m0.2) $$ []
    · iexact HprJ
    ihave Hbun := Hbw $$ %γB %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx)
      %(fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
      %(bootP (storage.openLimit cfg)) %(fun _ => mvcc.api.mvccW gx3)
      %(fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
          (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg))))
      %γ0 %π0 %Hk0 %hHk0 HKp Hpath
    iunfold bkRecPartsQ at Hbun
    icases Hbun with ⟨%J, HpQ, HrenS, Hcont⟩
    imodintro
    iframe Hnc
    iexists πJ, Dj, (fun _ => mvcc.api.mvccW gx3), γB.db, Rj, iprop(True), c1R, s1R, FR,
      (fun γB' => PrRev (γA.withPh (futPhys πJ γB'))), HkJ
    isplitr
    · ipureintro; exact ⟨rfl, hfrR, trivial⟩
    iintro Hsl'
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [Hsl' Hsl'']
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hsl''
      · simp only [↓reduceIte]; iexact Hsl'
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave HcreateJ := snap_createR (Rw := TRow.triv) (hrs := by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci])) cl γA πJ (bootP (storage.openLimit cfg)) Dj
      (mvcc.api.mvccW gx3) hmJ rfl hciK (Lk := Lk) (Pr := fun γB' => PrRev (γA.withPh (futPhys πJ γB')))
      $$ HmSJ HprJ' HinvA HpdJ HmtJa HckJ HlateW3 [] []
    · iintro %_; itrivial
    · iintro %_; itrivial
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
      (Pr := Pr (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
    ihave HoP : iprop(∀ is : Fs.Ino, storage.openPreR (GF := GF) cfg (storage.hooksIface bh)
        (bootP (storage.openLimit cfg)) Dj
        (fun _ => mvcc.api.mvccW gx3)
        (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
          (metaTMR cl (futPhys πJ γB') γB' (bootP (storage.openLimit cfg))))
        (snapOpenKR cl γA πJ (bootP (storage.openLimit cfg)) Dj (fun _ => iprop(True)) (fun _ _ => iprop(True))
          (fun γB' => PrRev (γA.withPh (futPhys πJ γB'))))
        (bmJ p.1 Dj is) (fun γB' => PrRev (γA.withPh (futPhys πJ γB'))) HkJ) $$ [HcreateJ HqJ HlsJP]
    · iintro %is
      iunfold storage.openPreR
      iframe Hfg HhkRJ Hvoff Hzlg
      isplitr
      · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hmJ hsvJ, rfl, hdd⟩
      iintro %i0 %γ' ⟨Hhk, Hhc, Hbf⟩
      imod HcertJ $$ %is %i0 %γ' HqJ with ⟨HqJ, HicJ⟩
      imod HcreateJ $$ HqJ %γ' [Hhk Hhc Hbf] with ⟨HW, HPk, HK, Hlaw⟩
      · iframe Hhk Hhc Hbf
      ihave HPrJ := HseedJ $$ %γ' [HlsJP]
      · iExactEq HlsJP; rfl
      imodintro
      iframe HW HPk HK HicJ HPrJ Hlaw
    ihave #Hsp : iprop(□ (bootIdx (GF := GF) γA.reg γA.dn πJ.m0.1 -∗
        ⌜πJ.m0.1 = W64 0⌝ ∨ □ srvCIP cl γ0.reg γ0.dn πJ.m0.1 πJ.m0.2 (W64 0))) $$ []
    · iintro !> #Hb
      icases HprJ' with (%h | #h)
      · ileft; ipureintro; exact h
      · iright; imodintro
        iunfold srvCIP
        iframe h
        iright; iexact Hb
    iunfold recSnapPreMPr
    iunfold rsbRecPreMQPr
    rw [hmdI]
    iframe HmtJb HwrJ HlsJ Hsp
    iexists (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))), iprop(True), (Hk0 γB)
    iframe HnBS HnSC Hop1 Hcr HoP
    iexists js
    iframe Hheld
    iexists J
    iframe HpQ Hcont
    iintro %D0 #Hra %ht
    iapply HrenS $$ %D0 Hra %ht
  (try wp_auto)
  icases Hr with (⟨⟨%Herr, %Hsn, %Hbe'⟩, -, Hst, Hown, Hrt, HslE, HRh, -⟩ | ⟨%Herr, Hfiles, Hsn, Hr⟩ |
    Hto)
  · subst Hbe'
    obtain ⟨ei, rfl⟩ : ∃ ei, err' = GoInterface.ok ei := by
      cases err' with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    (try wp_auto)
    icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, -, -, HslN, -, -⟩
    iunfold backend.rdOpenRest at HoR
    icases HoR with ⟨Hop, Hos⟩
    ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
    · cases beE
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
      · simp only [↓reduceIte]; iexact HslE
    iunfold metaSlot at Hslot
    icases Hslot with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave #Hcr := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
      (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
      (Pr := Pr (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
    wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
        (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True)
        (Pr (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) (md0.at ik).tagOf)
      $$ [Hop1] as %ec -
    · iframe HnBS HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    ipureintro
    intro h; cases h
  · subst Herr
    (try wp_auto)
    ihave Hfiles := HFxb $$ Hfiles
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ | Hr)
    · subst Hbe'
      obtain rfl := hIr0 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)
      obtain rfl := hQ0 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)
      rw [hQx2 (by have h2 : uint.Z σ.base.index' ≤ uint.Z m0.1 := hle; omega)]
      imod boot_end (Rw := TRow.triv) γA (Lk := Lk) $$ HinvA Hbtok with #HbtEnd
      icases HRh with ⟨HRS, Hoh, HoR, Hpath, -, -, -, -, -, -, -, HslN, -, HRk⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · (try wp_auto)
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D, Hk0
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitr
        · ipureintro; exact hHk0
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        icases Hpath with ⟨Hpath, HKp⟩
        iframe HRS HKp
        isplitr
        · ipureintro
          exact ⟨hle, rfl, rfl⟩
        ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir0 γB') (Q0 γB')))
          (Pr' := fun _ => Pr γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        · iunfold bootBackendNewM
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft
          iframe HwbL HoAB
      · ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) b
          (Pr (γ0.withPh (futPhys π0 γB))) $$ HnB
        wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
          (Pr (γ0.withPh (futPhys π0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
        · iexact Hst
        ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iexact Hmeta
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
          · iframe Hos HoM
          ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
          · iframe Hoh Hop Hos
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
            (Pr := Pr (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
          wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True)
            (Pr (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) (md0.at ik).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS HnSC Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdM, HoM⟩
        ihave HnRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd HrdM]
        · iframe HnRd HrdM
        ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
        · iframe Hos HoM
        ihave HoAB := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
        · iframe Hoh Hop Hos
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB b gx (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA, cil, bootKB γB b gx (storage.openLimit cfg), D, Hk0
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, hm0, rfl⟩
        isplitr
        · ipureintro; exact hHk0
        isplitl [Hwb2]
        · iunfold backend.wbTok
          iexact Hwb2
        ileft
        icases Hpath with ⟨Hpath, HKp⟩
        iframe HRS HKp
        isplitr
        · ipureintro
          exact ⟨hle, rfl, rfl⟩
        ihave Hpath := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx)
          (Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB))
            (metaTMR cl (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
          (γ' := (bootKB γB b gx (storage.openLimit cfg)).γB)
          (P' := (bootKB γB b gx (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB b gx (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA (metaTMR cl γA.ph γB' (bootKB γB b gx (storage.openLimit cfg)).P (Ir0 γB') (Q0 γB')))
          (Pr' := fun _ => Pr γA) (Hk' := fun _ => Hk0 γB) $$ Hpath
        isplitl [Hst Happ Hown Hrt HwReg Hpath]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HwReg Hpath HisCI0 HbtEnd HhkAt Hbfile HinvA
          isplitr
          · ipureintro; rfl
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            isplitr
            · ipureintro; left; rfl
            iapply ciLoadSup_of_loaded
            simp [stLoaded, γA, π', π0]
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA γB (bootP (storage.openLimit cfg)) b _ rfl rfl rfl rfl)
            iunfold applyMetaAt
            isplitr
            · ipureintro; exact Hbq
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact Hmeta
          isplitr
          · iunfold bootMetaAt
            isplitr
            · ipureintro; exact Hbq
            first | iexact Hmeta | (imodintro; iExactEq Hmeta; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact Hbq | rfl
            first | iexact HrtAx | (imodintro; first | iexact HrtAx | (iExactEq HrtAx; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA
          ipureintro
          exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
            hclP'⟩
        · iunfold bootBackendNewM
          isplitr [HnCk]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS HnSC HnV HnH HnRB HnRd HnDl HnFk HnSr HnTok HnOk
          iunfold bootLeft
          iframe HwbL HoAB
    · icases Hr with ⟨%hlt, -, HRk, -, %is, %b2, %γB2, %i1, %Hbe', Hst, #Hregd, Hown, Hrt, HrN, #HhkN, HpathN, HR',
        #HbfN, Hren⟩
      subst Hbe'
      obtain rfl := hIrN (by exact hlt)
      obtain rfl := hQN (by exact hlt)
      let γA2 := γA.withPh (futPhys πN γB2)
      ihave #HinvA2 : inv applyN (consInv (GF := GF) γA2 TRow.triv Lk) $$ []
      · rw [show consInv (GF := GF) γA2 TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]; iexact Hinv
      ihave #HesPkgR5 : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #HmSA2 := bootstrapBackend.metaSnap.rowsAt hMS cl γA2 hγrd Lk $$ [$HinvA2 $HesPkgR5]
      iunfold applyThread at Hst
      icases Hst with ⟨Hst, Hcu⟩
      rw [show bootTok (GF := GF) γA = bootTok γA2 from rfl]
      imod boot_mint (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok Hcu with ⟨Hbtok, Hcu, #Hbi2⟩
      imod boot_end (Rw := TRow.triv) γA2 (Lk := Lk) $$ HinvA2 Hbtok with #HbtEnd2
      have hlt' : uint.Z m0.1 < uint.Z σ.base.index' := hlt
      ihave #HprN := HRSp $$ %hlt'
      ihave #Hsup2 : iprop(⌜(if beE then ms.1 else W64 0) = γA2.m0.1 ∨ (if beE then ms.1 else W64 0) = W64 0⌝ ∗
          ciLoadSup (GF := GF) cl γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩) $$ []
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · ipureintro; simp
          iunfold ciLoadSup
          icases HprN with (%h | #h)
          · ileft; ipureintro
            show (stLoaded γA2 ⟨W64 0, ms.1, W64 0, false⟩ = ⟨W64 0, ms.1, W64 0, false⟩)
            simp [stLoaded]; exact h
          · iright; imodintro; iframe h; iexact Hbi2
        · simp only [↓reduceIte]
          isplitr
          · ipureintro; left; rfl
          iapply ciLoadSup_of_loaded
          simp [stLoaded, γA2, πN]
      ihave Hst : applyThread (GF := GF) γA2 ⟨if beE then ms.1 else W64 0, γA2.m0.1, W64 0, false⟩ $$ [Hst Hcu]
      · iunfold applyThread; iframe Hst Hcu
      iunfold recSnapNewMPr at HrN
      icases HrN with ⟨HrN, #HbmN, HnCk2⟩
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnBS2, #HnSC2, ⟨Ho2, Hwb2a⟩, HnV2, HnH2, HnRB2, HnRd2, HnDl2, HnFk2, HnSr2, HnTok2, HnOk2⟩
      ihave #HnB2 := backend.isBackendS_isBackend _ _ _ _ _ _ _ (Pr γA2) $$ HnBS2
      ihave #HrtA2 := hRT0 γA2 TRow.triv Lk $$ [$HinvA2 $HesPkgR5]
      have hHrtA2P : ciKeys (bootP (storage.openLimit cfg)) ∧ γA2.ph.hkc = γB2.hkc ∧ γA2.ph.rs = γA2.ci.rs :=
        ⟨hciK, rfl, (by first | rfl | (rw [hγci]) | (show _ = γ0.ci.rs; rw [hγci]))⟩
      ihave #HrtA2 := HrtA2 $$ %γB2 %(bootP (storage.openLimit cfg)) %hHrtA2P HnB2
      ihave #HrtA2x := HrtA2
      iunfold bootMetaAtRT0 at HrtA2x
      icases HrtA2x with ⟨-, #HrtA2x⟩
      ihave #HbmN' := HbmN
      iunfold bootMetaAt at HbmN'
      icases HbmN' with ⟨%HbqN, -⟩
      icases toks_take γB2.wb backend.wbInit (N + 7) (by omega) $$ Hwb2a with ⟨Hwb2a, HwbL2⟩
      icases toks_take γB2.wb _ 1 (by omega) $$ Hwb2a with ⟨-, Hwb1N⟩
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨HnRd2, HrdM⟩
      ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdM HoM]
      · iunfold metaSlot; iframe HrdM HoM
      wp_if_destruct
      · (try wp_auto)
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds, HkN
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, (hDs hlt).1, rfl⟩
        isplitr
        · ipureintro; exact hHkN hlt
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        isplitr
        · ipureintro
          exact ⟨hlt, rfl, rfl⟩
        iexists is, i1
        ihave HpathN := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx2)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πN γB))
            (metaTMR cl (futPhys πN γB) γB (bootP (storage.openLimit cfg)) (IrN γB) (QN γB)))
          (γ' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gx2 (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P (IrN γB') (QN γB')))
          (Pr' := fun _ => Pr γA2) (Hk' := fun _ => HkN γB2) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; first | exact hk | simp
            iexact Hls
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact HbqN | rfl
            first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewM
          isplitr [HnCk2]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk2
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
          iunfold bootLeft
          iframe HwbL2 HoAB
      · ihave #HmSz := backend.metricsInv_of_isBackend γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2)
          (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2))) b2
          (Pr γA2) $$ HnB2
        wp_apply (hSize b2) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2)
          (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2)))
          (Pr γA2) b2) $$ [$Hbpkg $HnB2] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        ihave Hst : applyThread (GF := GF) (γA2) ⟨ms.1, γA2.m0.1, W64 0, false⟩ $$ [Hst]
        · try simp only [↓reduceIte]
          iexact Hst
        ihave #HmV := bootMetaAt_gate (γA2) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨ms.1, γA2.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp [γA2, πN] | simp [γA2, πN, futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvA2 []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iunfold bootMetaAt at HbmN
          icases HbmN with ⟨-, #HbmN⟩
          iexact HbmN
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA2.m0)
            iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread γA2 ⟨ms.1, γA2.m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
        · iapply pureMeta_viewOpen
        (try wp_auto)
        cases ev with
        | ok ei =>
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave HslotC := Hslot2
          iunfold metaSlot at HslotC
          icases HslotC with ⟨-, HoM⟩
          ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
          · iframe Hos2 HoM
          ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
          · iframe Hoh2 Hop2 Hos2
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg))
            (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2)))
            (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2)))
            iprop(True) b2 (Pr := Pr γA2) (Hk := HkN γB2)
          wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx2)
            (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2)))
            (batchLockInv γA2 (metaTMR cl (futPhys πN γB2) γB2 (bootP (storage.openLimit cfg)) (IrN γB2) (QN γB2)))
            iprop(True) (Pr γA2) (HkN γB2) b2 iprop(True) iprop(True) ((bmJ σ.base.index' Ds is).at i1).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS2 HnSC2 Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdM, HoM⟩
        ihave HnRd2 := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HnRd2 HrdM]
        · iframe HnRd2 HrdM
        ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
        · iframe Hos2 HoM
        ihave HoAB := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
        · iframe Hoh2 Hop2 Hos2
        obtain ⟨hbr', hciK', hhP', hWf', -, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP', hclP'⟩ :=
          bootKB_P γB2 b2 gx2 (storage.openLimit cfg) hlim0 hlim1
        iapply HΦ
        iright; ileft
        iframe Harea Hfiles HRk
        isplitr
        · ipureintro; rfl
        iexists _, γA2, cil, bootKB γB2 b2 gx2 (storage.openLimit cfg), Ds, HkN
        iframe «$r0» Hsn
        isplitr
        · ipureintro
          exact ⟨hbeE, (hDs hlt).1, rfl⟩
        isplitr
        · ipureintro; exact hHkN hlt
        isplitl [Hwb1N]
        · iunfold backend.wbTok
          iexact Hwb1N
        iright
        iframe HR' Hren
        isplitr
        · ipureintro
          exact ⟨hlt, rfl, rfl⟩
        iexists is, i1
        ihave HpathN := openOutM_congrR rfl rfl rfl rfl rfl rfl (γ := γB2) (P := bootP (storage.openLimit cfg)) (W := fun _ => mvcc.api.mvccW gx2)
          (Pk := fun γB => batchLockInv (γA.withPh (futPhys πN γB))
            (metaTMR cl (futPhys πN γB) γB (bootP (storage.openLimit cfg)) (IrN γB) (QN γB)))
          (γ' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).γB)
          (P' := (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P) (W' := fun _ => mvcc.api.mvccW (bootKB γB2 b2 gx2 (storage.openLimit cfg)).gx)
          (Pk' := fun γB' => batchLockInv γA2 (metaTMR cl γA2.ph γB' (bootKB γB2 b2 gx2 (storage.openLimit cfg)).P (IrN γB') (QN γB')))
          (Pr' := fun _ => Pr γA2) (Hk' := fun _ => HkN γB2) $$ HpathN
        isplitl [Hst Happ Hown Hrt HwReg2 HpathN]
        · iunfold bootBackendRowsRX
          iframe Happ Hown Hrt HpathN HbtEnd2 HinvA2
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact HisCI0
          isplitr
          · iexists cfg.Logger'; iexact Hbh
          isplitl [Hst]
          · iexists _
            iframe Hst
            icases Hsup2 with ⟨%hk, #Hls⟩
            isplitr
            · ipureintro; exact hk
            first | iexact Hls | (iExactEq Hls; simp)
          isplitr
          · iintro Hsl
            iapply (applyMeta_of_at γA2 γB2 (bootP (storage.openLimit cfg)) b2 _ rfl rfl rfl rfl)
            iapply applyMetaAt_of_boot
            isplitl [Hsl]
            · iExactEq Hsl; rfl
            iexact HbmN
          isplitr
          · first | iexact HbmN | (iExactEq HbmN; rfl)
          isplitr
          · iunfold bootMetaAtRT0
            isplitr
            · ipureintro; first | exact HbqN | rfl
            first | iexact HrtA2x | (imodintro; first | iexact HrtA2x | (iExactEq HrtA2x; rfl))
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hγrd⟩
          isplitr
          · iexact HmSA2
          isplitr
          · ipureintro
            exact ⟨rfl, hbr', hciK', hhP', hWf', rfl, hlpP', halP', hauP', hauuP', haurP', hmbP', hmrP',
              hclP'⟩
          iframe HhkN HwReg2 HbfN
        · iunfold bootBackendNewM
          isplitr [HnCk2]
          rotate_left
          · rw [bootKB_P_eq]
            iExactEq HnCk2
            rfl
          iunfold backend.newPostKM
          rw [bootKB_P_eq]
          iframe HnBS2 HnSC2 HnV2 HnH2 HnRB2 HnRd2 HnDl2 HnFk2 HnSr2 HnTok2 HnOk2
          iunfold bootLeft
          iframe HwbL2 HoAB
  · -- torn files outcome (`nt = false`; handles both `beExist = false` and `beExist = true`)
    icases Hto with ⟨%Herr, Hft, %p, %hpb, Hsn, Hr⟩
    obtain ⟨Herr, hntF⟩ := Herr
    subst Herr
    (try wp_auto)
    icases Hr with (⟨⟨%hle, %Hbe'⟩, Hst, Hown, Hrt, HslE, HRh⟩ |
      ⟨%hlt, %π1, %D1, %W1, %γd1, %R1, %K1, %PrRev, %HkRev, %hπ1, -, -, -, %is, %b2, %γB2, %i1, %Hbe', Hst, -, Hown, Hrt, HrN, -, -, -, -, -⟩)
    · subst Hbe'
      icases HRh with ⟨-, Hoh, HoR, -, -, -, -, -, -, -, -, HslN, -, -⟩
      iunfold backend.rdOpenRest at HoR
      icases HoR with ⟨Hop, Hos⟩
      ihave Hslot : metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b $$ [HslE HslN]
      · cases beE
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HslN
        · simp only [↓reduceIte]; iexact HslE
      wp_if_destruct
      · (try wp_auto)
        iapply HΦ
        iright; iright
        iframe Harea Hft
        isplitr
        · ipureintro; exact ⟨rfl, hntF⟩
        iexists _, p
        iframe «$r0»
        isplitr
        · ipureintro; exact hpb
        iexact Hsn
      · ihave #HmSz := backend.metricsInv_of_isBackend γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) b
          (Pr (γ0.withPh (futPhys π0 γB))) $$ HnB
        wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
          (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
          (Pr (γ0.withPh (futPhys π0 γB))) b) $$ [$Hbpkg $HnB] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        ihave Hst : applyThread (GF := GF) (γA) ⟨γA.m0.1, m0.1, W64 0, false⟩ $$ [Hst]
        · iexact Hst
        ihave #HmV := bootMetaAt_gate (γA) γB (bootP (storage.openLimit cfg)) b _ ⟨γA.m0.1, m0.1, W64 0, false⟩ ⟨rfl, Or.inr rfl⟩ (Lk := Lk) $$ HinvA []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iexact Hmeta
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta γA.m0)
            iprop(metaSlot (GF := GF) γB (bootP (storage.openLimit cfg)) b ∗ applyThread γA ⟨γA.m0.1, m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot $Hst] as %ev ⟨Hslot, Hst⟩
        · iapply pureMeta_viewOpen
        iunfold metaSlot at Hslot
        icases Hslot with ⟨HrdV, HoV⟩
        (try wp_auto)
        cases ev with
        | ok ei =>
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoV]
          · iframe Hos HoV
          ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
          · iframe Hoh Hop Hos
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB (bootP (storage.openLimit cfg))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True) b
            (Pr := Pr (γ0.withPh (futPhys π0 γB))) (Hk := Hk0 γB)
          wp_apply (hClose γB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx)
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB)))
            (batchLockInv γA (metaTMR cl π' γB (bootP (storage.openLimit cfg)) (Ir0 γB) (Q0 γB))) iprop(True)
            (Pr (γ0.withPh (futPhys π0 γB))) (Hk0 γB) b iprop(True) iprop(True) (md0.at ik).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS HnSC Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        iapply HΦ
        iright; iright
        iframe Harea Hft
        isplitr
        · ipureintro; exact ⟨rfl, hntF⟩
        iexists _, p
        iframe «$r0»
        isplitr
        · ipureintro; exact hpb
        iexact Hsn
    · subst Hbe'
      iunfold recSnapNewMPr at HrN
      icases HrN with ⟨HrN, #HbmN, -⟩
      iunfold backend.newPostKM at HrN
      icases HrN with ⟨#HnBS2, #HnSC2, ⟨Ho2, -⟩, -, -, -, HnRd2, -, -, -, -⟩
      ihave #HnB2 := backend.isBackendS_isBackend _ _ _ _ _ _ _ (PrRev γB2) $$ HnBS2
      icases (backend.bOpen_one_pool γB2).1 $$ Ho2 with ⟨Hoh2, Hop2, Hos2⟩
      icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos2 with ⟨Hos2, HoM⟩
      icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd2 with ⟨-, HrdV⟩
      wp_if_destruct
      · (try wp_auto)
        iapply HΦ
        iright; iright
        iframe Harea Hft
        isplitr
        · ipureintro; exact ⟨rfl, hntF⟩
        iexists _, p
        iframe «$r0»
        isplitr
        · ipureintro; exact hpb
        iexact Hsn
      · ihave #HmSz := backend.metricsInv_of_isBackend γB2 (bootP (storage.openLimit cfg)) (W1 γB2)
          (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg))))
          b2 (PrRev γB2) $$ HnB2
        wp_apply (hSize b2) $$ [$Hbpkg $HmSz] as %s1 -
        wp_apply (hSIU γB2 (bootP (storage.openLimit cfg)) (W1 γB2)
          (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg))))
          (PrRev γB2) b2) $$ [$Hbpkg $HnB2] as %s2 -
        (try wp_auto)
        wp_apply hI64 as %f1 -
        wp_apply hHB as %str1 -
        wp_apply hStr as %f2 -
        wp_apply hI64 as %f3 -
        wp_apply hHB as %str2 -
        wp_apply hStr as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %fsl2 -
        wp_auto
        wp_apply hInfo
        · iexact Hzlg
        (try wp_auto)
        ihave Hst : applyThread (GF := GF) (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ $$ [Hst]
        · try simp only [↓reduceIte]
          iexact Hst
        ihave Hslot2 : metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 $$ [HrdV HoM]
        · iunfold metaSlot; iframe HrdV HoM
        ihave #HinvB2 : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk) $$ []
        · rw [show consInv (GF := GF) (γA.withPh (futPhys π1 γB2)) TRow.triv Lk = consInv γ0 TRow.triv Lk from rfl]
          iexact Hinv
        ihave #HmV := bootMetaAt_gate (γA.withPh (futPhys π1 γB2)) γB2 (bootP (storage.openLimit cfg)) b2 _ ⟨π1.m0.1, π1.m0.1, W64 0, false⟩ ⟨rfl, Or.inr (by first | rfl | simp | simp [futPhys, ApplyNames.withPh])⟩ (Lk := Lk) $$ HinvB2 []
        · iunfold bootMetaAt
          isplitr
          · ipureintro; rfl
          iunfold bootMetaAt at HbmN
          icases HbmN with ⟨-, #HbmN⟩
          iexact HbmN
        iunfold isMetaBackend at HmV
        icases HmV with ⟨%bi, %Hbi, #HRTx⟩
        cases Hbi
        wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
        wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑applyN) (pureMeta (γA.withPh (futPhys π1 γB2)).m0)
            iprop(metaSlot (GF := GF) γB2 (bootP (storage.openLimit cfg)) b2 ∗ applyThread (γA.withPh (futPhys π1 γB2)) ⟨π1.m0.1, π1.m0.1, W64 0, false⟩))
          $$ [$Hschpkg $Hzlg $Hrtx $Hslot2 $Hst] as %ev ⟨Hslot2, Hst⟩
        · iapply pureMeta_viewOpen
        iunfold metaSlot at Hslot2
        icases Hslot2 with ⟨HrdV, HoM⟩
        (try wp_auto)
        cases ev with
        | ok ei =>
          (try wp_auto)
          wp_apply hZE as %fe -
          wp_apply wp_slice_literal
          isplitr
          · ipureintro; rfl
          iintro %fsl3 -
          wp_auto
          wp_apply hErr
          · iexact Hzlg
          (try wp_auto)
          ihave Hos2 := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos2 HoM]
          · iframe Hos2 HoM
          ihave Hop1 := (backend.bOpen_one_pool γB2).2 $$ [Hoh2 Hop2 Hos2]
          · iframe Hoh2 Hop2 Hos2
          ihave #Hcr2 := backend.commitReq_true (GF := GF) γB2 (bootP (storage.openLimit cfg))
            (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg))))
            (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg))))
            iprop(True) b2 (Pr := PrRev γB2) (Hk := HkRev γB2)
          wp_apply (hClose γB2 (bootP (storage.openLimit cfg)) (W1 γB2)
            (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg))))
            (batchLockInv (γA.withPh (futPhys π1 γB2)) (metaTMR cl (futPhys π1 γB2) γB2 (bootP (storage.openLimit cfg))))
            iprop(True) (PrRev γB2) (HkRev γB2) b2 iprop(True) iprop(True) ((bmJ p.1 D1 is).at i1).tagOf) $$ [Hop1] as %ec2 -
          · iframe HnBS2 HnSC2 Hop1 Hcr2
          (try wp_auto)
          iapply HΦ
          ileft
          ipureintro
          intro h; cases h
        | nil =>
        (try wp_auto)
        iapply HΦ
        iright; iright
        iframe Harea Hft
        isplitr
        · ipureintro; exact ⟨rfl, hntF⟩
        iexists _, p
        iframe «$r0»
        isplitr
        · ipureintro; exact hpb
        iexact Hsn

open backend storage in
/-- **The first start of `bootstrapBackend` on a free backend name** (`specFresh`): `wp_proofFirstExist` at `fileFree`,
`Exist` by `hExF`, the post's path row `openOutM … .plain` with `dbOpts` dropped. (#34, 2026-12-28; the proof was
`bootstrapBackend.spec_fresh`'s.) -/
theorem bootstrapBackend.wp_proofFresh
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := GF))
    (hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) true)
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG)) :
    bootstrapBackend.specFresh (GF := GF) (hG := hG) := by
  intro _ _ cfg N cl Lk Ir Q h1 h2 h3 h4 h5
  have hEx : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      backend.fileFree (config.backendPathOf cfg.DataDir') }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; backend.fileFree (config.backendPathOf cfg.DataDir') ∗
        ⌜(b = false → (∅ : backend.Data) = ∅) ∧ (b = true → False)⌝ }} := by
    iintro %Φ Hpre HΦ
    wp_apply (hExF (config.backendPathOf cfg.DataDir')) $$ [Hpre] as Hf
    · iexact Hpre
    iapply HΦ
    iframe Hf
    ipureintro
    exact ⟨fun _ => rfl, fun h => nomatch h⟩
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, ⟨Hfree, HQ⟩, HLB, HIr⟩ HΦ
  wp_apply (bootstrapBackend.wp_proofFirstExist true hBP hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut hUR hID hName hSafe hWA hMS hSize hSIU hHB hI64 hStr hVal hErr hZE hClose hSBD
      cfg N cl Lk Ir Q (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True))
      (backend.fileFree (config.backendPathOf cfg.DataDir')) .plain ∅
      (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) False h1 h2 h3 h4 h5 hEx)
    $$ [Hfg Hfree HLB HIr HQ] as %bkl %err Hr
  · iframe Hfg Hfree HLB HIr HQ
    try iframe #
    isplitr
    · ipureintro; exact Or.inl rfl
    isplitr
    · iintro Hf - %P %W %Pk
      simp only [newFileM]
      iapply fileHolds_of_fileFree $$ Hf
    isplitr
    · iapply bootOpenLaw_of_bootIcLaw
      iintro !> %_
      iunfold bootIcLaw
      iintro !> %_ %_ %_ %_ %_
      simp only [BModeF.at, kbIcM]
      itrivial
    simp only [bootSyncLaw]
    iempintro
  iapply HΦ
  icases Hr with (%hx | ⟨%Herr, %bk, %γA, %cil, %d, %D, %i0, %Hk, Hbk, %hpure, %hHk, Hrows, Hnew, Hwb, -⟩)
  · first | exact hx.elim | exact hx.2.elim
  subst hHk
  isplitr
  · ipureintro; exact Herr
  iexists bk, γA, cil, d, D
  iframe Hbk Hwb
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1⟩
  isplitl [Hrows]
  · iapply (bootBackendRows_mono _ _ _ _ _ _ _ _ _ true)
    iframe Hrows
    simp only [storage.openOutM]
    iintro ⟨Hp, -⟩
    iexact Hp
  rw [bootBackendNew_M]
  iExactEq Hnew
  simp [BModeF.at, BMode.tagOf]


end proof

end EtcdGrove
end Perennial
