/- Offline restore does not cut the WAL. The unbuffered file channel
requires an impossible reply from a receiver, so the worker cannot
complete the send arm. Closing donec lets it remove and close 0.tmp.
The errc close returns the full claim to the caller. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateExistingAllocLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

namespace WalFs

def offlineReturned (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino) (qc : Qp) : IProp GF :=
  iprop(osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
    ∃ h : NamesH, osNames j (.only [pipeTmp 0]) (DFrac.own 1) h ∗ ⌜h.cur !! pipeTmp 0 = none⌝)

def isOfflinePipe (fp : Loc) (γ : PipeNames) (R : Roots) (dir : GoString)
    (dq : DFrac) (j : Ino) (qc : Qp) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"dir" fp ↦□ dir ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"size" fp ↦□ W64 64000000 ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"filec" fp ↦□ γ.fc ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"errc" fp ↦□ γ.ec ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"donec" fp ↦□ γ.dc ∗
    isHsn (V := Loc) γ.f γ.fc (fun _ _ => iprop(True)) (fun _ => iprop(False)) ∗
    isSpsc (V := GoInterface) γ.e γ.ec (fun _ _ => iprop(False))
      (fun _ => offlineReturned R dir dq j qc) ∗
    ownBroadcastChan γ.dc γ.d (pipeClosedW γ) .Unknown)

instance isOfflinePipe_persistent (fp : Loc) (γ : PipeNames) (R : Roots) (dir : GoString)
    (dq : DFrac) (j : Ino) (qc : Qp) :
    Persistent (isOfflinePipe (GF := GF) fp γ R dir dq j qc) := by
  unfold isOfflinePipe; infer_instance

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

private theorem remove_first (R : Roots) (dir : GoString) (dq : DFrac) (j i : Ino)
    (h : NamesH) (qc : Qp) (hcur : h.cur !! pipeTmp 0 = some (.file i))
    (hfs : FsNoErr) (hpf : PathFits (child dir (pipeTmp 0))) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗
        osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
        osNames j (.only [pipeTmp 0]) (DFrac.own 1) h }}
      (App (Val (@! os.Remove)) (Val #(child dir (pipeTmp 0))))
    {{ RET #interface.nil; offlineReturned R dir dq j qc }} := by
  iintro %Φ ⟨#Hpk, #Hos, #Hsi, Hp, Hperm, Hn⟩ HΦ
  have hq := Qp.half_add_half (1 : Qp)
  icases (osNames_join j _ _ _ h hq).2 $$ Hn with ⟨Hn1, Hn2⟩
  wp_apply walfs.os.wp_RemoveFileSnc dir (pipeTmp 0) j i R dq h _ _ qc
    (rmFileOut j (pipeTmp 0) i h (DFrac.own (1 : Qp).half))
    (pipeTmp_nameOk 0) hcur hq $$ [$Hpk $Hos $Hsi $Hp $Hperm $Hn1 Hn2]
    as %err ⟨-, Hp, Hperm, %o, %ho, Hout1, Hout2⟩
  · iapply osAUnc_triv
    iexact Hn2
  have he := ho.2 ⟨hfs.on, hpf⟩
  subst err
  obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 (ho.1 rfl)
  isimp only [rmFileOut, claimOut] at Hout1 Hout2
  icases Hout1 with ⟨-, Hn1⟩
  icases Hout2 with ⟨-, Hn2⟩
  ihave Hn := (osNames_join j _ _ _ _ hq).1 $$ [Hn1 Hn2]
  · iframe
  iapply HΦ
  iunfold offlineReturned
  iframe Hp Hperm
  iexists _
  iframe Hn
  ipureintro
  simp only [NamesH.log]
  rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem]), GMap.lookup_delete]

end WalFs

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- The restore writer never asks for a cut. The only returning path
through the select is the done signal. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.filePipeline.run.wp_proofOffline
    (fp : Loc) (γ : PipeNames) (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino)
    (h : NamesH) (qc : Qp) (hcur : h.cur !! pipeTmp 0 = none) (hfs : FsNoErr)
    (hpf : PathFits (child dir (pipeTmp 0))) (hlen : dir.length < 2 ^ 60) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       osInv ∗ osSharedInv R ∗ isOfflinePipe fp γ R dir dq j qc ∗
       hsnSnd γ.f 0 ∗ spscProducer γ.e ([] : List GoInterface) ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.filePipeline go!"count" fp ↦ W64 0 ∗
       osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
       osNames j (.only [pipeTmp 0]) (DFrac.own 1) h }}
      (App (Val (fp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.filePipeline.ty
        @!! go!"run")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hos, #Hsi, #Hfp, Hsnd, Hprod, Hcnt, Hp, Hperm, Hc⟩
  iunfold isOfflinePipe at Hfp
  icases Hfp with ⟨#Hdir, #Hsz, #Hfc, #Hec, #Hdc, #Hhsn, #Hspsc, #Hbc⟩
  try wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_for_bind
  wp_for_step
  wp_apply +noauto (go_etcd_io.etcd.server.v3.storage.wal.filePipeline.alloc.wp_proofOffline
    fp R dir dq j h qc hcur hfs hpf hlen)
    $$ [$Hpkg $Hos $Hsi $Hdir $Hsz $Hcnt $Hp $Hperm $Hc] as %lf ⟨Hp, Hperm, Hfile⟩
  wp_auto_lc 3
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, γ.fc, γ.f.ch, lf
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply isHsn_is_chan $$ Hhsn
    iapply hsn_send_au γ.f γ.fc lf (fun _ _ => iprop(True)) (fun _ => iprop(False)) 0 _
      $$ [$Hlc1 $Hlc2 $Hlc3] Hhsn Hsnd []
    · itrivial
    inext
    iintro - Hfalse
    iexfalso
    iexact Hfalse
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, γ.dc, γ.d
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
    iapply broadcast_chan_receive γ.dc γ.d (pipeClosedW γ) _ .Unknown $$ Hbc
    iintro -
    try wp_auto
    iunfold fileOffline at Hfile
    icases Hfile with ⟨%f, %fd, %i, %m, %h', %lo, %lk, #Hlf, Hf, Hoff, Hfd, Hlks, -, -, Hn, %hpf'⟩
    iunfold fileutil.lockedFile at Hlf
    iStructNamed Hlf
    wp_method_call
    wp_call
    try wp_auto
    wp_apply walfs.os.File.wp_Name f fd _ _ $$ [$Hf] as Hf
    try wp_auto
    ihave #Hpko : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
    · iPkgInit
    wp_apply remove_first R dir dq j i h' qc hpf'.2.2.1 hfs hpf
      $$ [$Hpko $Hos $Hsi $Hp $Hperm $Hn] as Hleft
    try wp_auto
    wp_method_call
    wp_call
    try wp_auto
    ihave Hlt := fdLocks_toks fd _ $$ Hlks
    wp_apply walfs.os.File.wp_Close f fd _ _ $$ [$Hos $Hf $Hfd $Hlt] as %ce -
    try wp_auto
    wp_for_post
    wp_apply wp_spsc_close γ.e γ.ec (fun _ _ => iprop(False)) (fun _ => offlineReturned R dir dq j qc)
      ([] : List GoInterface) $$ [$Hspsc $Hprod $Hleft]
    try wp_auto
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_nil.2
  itrivial

/-- Start the worker with the one unused name. All other names remain
with the caller. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.newFilePipeline.wp_proofOffline
    (lg : Loc) (dir : GoString) (R : Roots) (dq : DFrac) (j : Ino) (h : NamesH) (qc : Qp)
    (hcur : h.cur !! pipeTmp 0 = none) (hfs : FsNoErr)
    (hpf : PathFits (child dir (pipeTmp 0))) (hlen : dir.length < 2 ^ 60) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       zapLoggerOk lg ∗ osInv ∗ osSharedInv R ∗
       osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
       osNames j (.only [pipeTmp 0]) (DFrac.own 1) h }}
      (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.newFilePipeline))
        (Val #lg)) (Val #dir)) (Val #(W64 64000000)))
    {{ (fp : Loc), RET #fp; ⌜fp ≠ null⌝ ∗ ∃ γ : PipeNames,
        isOfflinePipe fp γ R dir dq j qc ∗ pipeMain γ 0 }} := by
  wp_start as ⟨#Hlg, #Hos, #Hsi, Hp, Hperm, Hc⟩
  ihave %hlg := zapLoggerOk_ne_null lg $$ Hlg
  try wp_auto
  rw [decide_eq_false hlg]
  try wp_auto
  wp_apply (chan.wp_make1 (V := Loc)) as %fc %γfc ⟨#Hfc, -, Hofc⟩
  try wp_auto
  wp_apply (chan.wp_make2 (V := GoInterface) (W64 1)) as %ec %γec ⟨#Hec, -, Hoec⟩
  · ipureintro; decide
  try wp_auto
  wp_apply (chan.wp_make1 (V := Unit)) as %dc %γdc ⟨#Hdc, -, Hodc⟩
  try wp_auto
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γa, Halive⟩
  imod start_hsn (V := Loc) fc (fun _ _ => iprop(True)) (fun _ => iprop(False)) γfc
    $$ Hfc Hofc with ⟨%γf, %hγf, #Hhsn, Hsnd, Hrcv⟩
  imod start_spsc (V := GoInterface) ec (fun _ _ => iprop(False))
    (fun _ => offlineReturned (GF := GF) R dir dq j qc) γec
    $$ Hec [Hoec] with ⟨%γe, #Hspsc, Hprod, Hcons⟩
  · iright; iexact Hoec
  imod alloc_broadcast_chan (dghostVar (GF := GF) γa DFrac.discard true) γdc dc $$ Hdc Hodc
    with Hbc
  icases ownBroadcastChan_open _ _ _ _ $$ Hbc with ⟨%γch, #Hint, Hst⟩
  ihave Hbc := ownBroadcastChan_close dc γdc (dghostVar (GF := GF) γa DFrac.discard true)
    .Pending γch $$ [$Hint $Hst]
  ihave #Hbcu := ownBroadcastChan_close dc γdc (dghostVar (GF := GF) γa DFrac.discard true)
    .Unknown γch $$ [$Hint]
  let γ : PipeNames := ⟨fc, ec, dc, γf, γe, γdc, γa⟩
  icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨«$r0», %hfpn⟩
  iStructNamed «$r0»
  ipersist dir
  ipersist size
  ipersist filec
  ipersist errc
  ipersist donec
  ihave #Hfp : isOfflinePipe «$r0_ptr» γ R dir dq j qc $$ []
  · iunfold isOfflinePipe
    iframe #
    iapply (show ownBroadcastChan dc γdc (dghostVar (GF := GF) γa DFrac.discard true) .Unknown ⊢
          ownBroadcastChan γ.dc γ.d (pipeClosedW γ) .Unknown from .rfl) $$ Hbcu
  wp_apply wp_fork $$ [Hsnd Hprod count Hp Hperm Hc]
  · wp_apply (go_etcd_io.etcd.server.v3.storage.wal.filePipeline.run.wp_proofOffline
      «$r0_ptr» γ R dir dq j h qc hcur hfs hpf hlen)
      $$ [$Hpkg $Hos $Hsi $Hfp $Hsnd $Hprod count $Hp $Hperm $Hc]
    · rw [show W64 0 = (0 : w64) from rfl]; iexact count
    ipureintro; exact isPanic_intoVal _
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact hfpn
  iexists γ
  iframe Hfp
  iunfold pipeMain
  iframe

omit [FsSemOk] [go.BasicIntoValInj] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] in
/-- Close waits for the worker's deferred errc close. No messages are
sent, so the single receive yields the zero value of error. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.filePipeline.Close.wp_proofOffline
    (fp : Loc) (γ : PipeNames) (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino) (qc : Qp) :
    {{ isOfflinePipe (GF := GF) fp γ R dir dq j qc ∗ pipeMain γ 0 }}
      (App (Val (fp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.filePipeline.ty
        @!! go!"Close")) (Val #()))
    {{ RET #interface.nil; offlineReturned R dir dq j qc }} := by
  wp_start as ⟨#Hfp, Hmain⟩
  iunfold isOfflinePipe at Hfp
  icases Hfp with ⟨-, -, -, #Hec, #Hdc, -, #Hspsc, -⟩
  iunfold pipeMain at Hmain
  icases Hmain with ⟨-, Hcons, Hpend, Halive⟩
  imod dghostVar_update true γ.a false $$ Halive with Halive
  imod dghostVar_persist γ.a 1 true $$ Halive with #Hclosed
  ihave #Hcl : pipeClosedW γ $$ []
  · iunfold pipeClosedW; iexact Hclosed
  wp_auto
  wp_apply wp_broadcast_chan_close γ.dc γ.d (pipeClosedW γ) $$ [$Hpend $Hcl] as -
  wp_apply wp_spsc_receive γ.e γ.ec (fun _ _ => iprop(False)) (fun _ => offlineReturned R dir dq j qc) []
    $$ [$Hspsc $Hcons] as %v %ok Hok
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hok with ⟨Hleft, %he⟩
    subst v
    iapply HΦ $$ Hleft
  · simp only [↓reduceIte]
    icases Hok with ⟨Hfalse, -⟩
    iexfalso
    iexact Hfalse

end Perennial.EtcdGrove
