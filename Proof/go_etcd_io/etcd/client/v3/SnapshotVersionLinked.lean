/- SnapshotWithVersion reads the first response synchronously. The caller
keeps its header and version while the copy goroutine writes its blob. -/
module

public import Proof.go_etcd_io.etcd.client.v3.SnapshotClientLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb io.PipeExact
open go_etcd_io.etcd.api.v3 etcd_dist
open go_etcd_io.etcd.cache.v3 (statusErrOk)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt]

/-- The fields of the returned object correspond to the first decoded
response. Its snapshot reader starts at byte zero, including that first blob. -/
def versionedPipe (out : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (E : GoInterface → IProp GF)
    (finish : Completion GF := none) : IProp GF :=
  iprop(∃ (rc first ph : Loc) (c : SnapshotRespC),
    out ↦ go_etcd_io.etcd.client.v3.SnapshotResponse.mk ph
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.snapshotReadCloser.ty) #rc)
      c.version ∗
    optHdr ph c.header ∗ snapshotRespSend first c ∗
    ⌜Progress accept digest [] c⌝ ∗ clientPipe rc ci accept digest E finish)

omit [HasExt reflectExt] in
theorem recvEnd_clientErr (γ : StreamNames) (E : GoInterface → IProp GF)
    (xs : List SnapshotRespC) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ recvEnd γ E xs err ⊢ ⌜clientErr err⌝ := by
  unfold recvEnd
  iintro ⟨#Hio, -, -, -, (⟨#Heof, -⟩ | #He | ⟨-, #He, -⟩)⟩
  · ihave #Hok := client.eofOk_of_init rpctypesEtcdError_asTarget $$ Hio
    iunfold client.eofOk at Hok
    ihave ⟨%h, -⟩ := Hok $$ %err Heof
    ipureintro; exact h.2
  · iunfold cliStreamErr at He
    icases He with ⟨%h, -⟩
    ipureintro; exact h.2
  iunfold cliOpenErr at He
  icases He with ⟨%h, -⟩
  ipureintro; exact h.2

theorem maintenance.SnapshotWithVersion.wp_proofStream (mp conn : Loc) (nr : w64) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF) (R : IProp GF)
    (finish : Completion GF)
    (hopen : ∀ (r l : Loc) (sl : GoSlice) (vs : List GoInterface),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        retryMaintenanceAt r conn ∗ levelTok 0 ∗ R ∗
        l ↦ (zeroValDef : etcdserverpb.SnapshotRequest) ∗
        sl ↦*□ vs ∗ ownSliceCap (V := GoInterface) sl (DFrac.own 1) ∗ streamCallOptsOk vs }}
        (App (App (App (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty
          @!! go!"Snapshot")) (Val #(GoInterface.ok ci))) (Val #l)) (Val #sl))
      {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ opened st accept digest E finish) ∨
           (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }}) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      globalAddr go_etcd_io.etcd.client.v3.defaultStreamMaxRetries ↦□ nr ∗
      maintenanceRemoteAt mp conn ∗ maintenanceLogger mp ∗ ctxErrClient ci cd ∗ R }}
    (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"SnapshotWithVersion")) (Val #(GoInterface.ok ci)))
  {{ (out : Loc) (err : GoInterface), RET (PairV #out #err); levelTok 0 ∗
    ((⌜err = GoInterface.nil⌝ ∗ versionedPipe out ci accept digest E finish) ∨
    (⌜out = null ∧ err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  wp_start as ⟨Hlt, #Hnr, #Hrm, #Hml, #Hce, HR⟩
  iunfold maintenanceRemoteAt at Hrm
  icases Hrm with ⟨%r, %sl, #Hremote, #Hr, #Hopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  ihave #Hml' := Hml
  iunfold maintenanceLogger at Hml'
  icases Hml' with ⟨%lg, #Hlgf, #Hlg⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hz : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  try wp_auto
  wp_apply client.v3.wp_withMax as %ro #Hro
  ihave #Hro := optApplyKeep_ok _ _ _ $$ Hro
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  (try wp_auto)
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave Hocap := ownSliceCap_empty (GF := GF) (V := GoInterface) sl Hcap Hlen.2
  wp_apply wp_slice_append_persistent sl vs _ _ (DFrac.own 1) $$ [$Hsl $Hocap $Hsl1]
    as %copts ⟨#Hco, Hcocap, -⟩
  ihave #Hro1 : streamCallOptOk (GF := GF) (interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro) $$ []
  · unfold streamCallOptOk
    iright
    iexists ro
    iframe #
    ipureintro; rfl
  ihave #Hs1 := streamCallOptsOk_singleton _ $$ Hro1
  ihave #Hok' := streamCallOptsOk_of vs $$ Hok
  ihave #Hok2 := streamCallOptsOk_app vs [interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro] $$ [Hok' Hs1]
  · iframe #
  (try wp_auto)
  wp_apply hopen r _ copts _ $$ [Hlt HR «$a1» Hcocap] as %st %err ⟨Hlt, Hresult⟩
  · iframe #; iframe
  icases Hresult with (⟨%he, Hopen⟩ | ⟨⟨%hne, %hce⟩, #Hse⟩)
  rotate_left
  · cases err
    case nil => exact (hne rfl).elim
    rename_i ei
    try wp_auto
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply client.v3.wp_ContextError ci cd (GoInterface.ok ei) mC $$ [$Hse $HmC] as %err' ⟨%he', #Hse', -, -⟩
    · iframe #; ipureintro; exact fun _ => hce
    try wp_auto
    iapply HΦ
    iframe Hlt
    iright
    iframe Hse'
    ipureintro; exact ⟨rfl, he'.2 hne⟩
  subst err
  try wp_auto
  wp_apply client.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
  try wp_auto
  iunfold opened at Hopen
  icases Hopen with ⟨%si, %cursor, %hst, Hs, Htok⟩
  iunfold receives at Hs
  icases Hs with #Hs
  subst st
  wp_apply wp_pipe_receipt (finish := finish) E accept digest iprop(True) $$ [$Hio] as %pr %pw
    ⟨%π, %δ, #Hname, #Hpipe, Hw, #Hclose, #Hread, Hpos, #Hrc⟩
  ihave Hw : writer π iprop(True) false (payload []) $$ [Hw]
  · simp only [payload, List.flatMap_nil]; iexact Hw
  try wp_auto
  wp_apply Hs $$ [$Hio $Hlt $Htok] as %first %er ⟨Hlt, Hres⟩
  icases Hres with (⟨%he, %c0, Htok, %hp0, Hfirst⟩ | ⟨%γ, #Hend⟩)
  rotate_left
  · ihave #Hend' := recvEndWith.base finish γ E [] er $$ Hend
    ihave %hc := recvEnd_clientErr γ E [] er $$ [$Hio $Hend']
    iunfold recvEnd at Hend'
    icases Hend' with ⟨%hne, #Hstatus, -⟩
    cases er
    case nil => exact (hne rfl).elim
    rename_i ei
    try wp_auto
    wp_apply wp_publish_recvEnd (finish := finish) δ γ E accept digest π iprop(True) [] false mp pw
      (GoInterface.ok ei) .nil $$ [$Hpkg $Hml $Hname $Hclose $Hw $Hend]
    try wp_auto
    iapply HΦ
    iframe Hlt
    iright
    iframe Hstatus
    ipureintro; exact ⟨rfl, hne, hc⟩
  subst er
  try wp_auto
  -- Both goroutines only read the first decoded response.
  imod snapshotRespRecv_freeze first c0 ⊤ $$ Hfirst with #Hsend
  ihave #Ha := Hsend
  iunfold snapshotRespSend at Ha
  icases Ha with ⟨#Ha, -⟩
  iunfold snapshotRespRoC at Ha
  icases Ha with ⟨%hnn, #Hsub, -⟩
  iunfold snapshotRespSubs at Hsub
  icases Hsub with ⟨%ph, %bl, #Hheader, -, #Hblob, #Hbytes, #Hversion, #Hopt⟩
  ipersist ss
  ipersist m
  ipersist pw
  ipersist resp
  wp_apply wp_fork_level0 $$ [Htok Hw]
  · iintro Hl
    try wp_auto
    wp_apply maintenance.save.wp_blob mp first pw π iprop(True) (2 ^ 63) (fun _ => True)
      (onEOF iprop(False)) bl DFrac.discard DFrac.discard (payload []) c0.blob false
      ⟨Nat.le_of_lt hp0.1, fun _ => trivial⟩
      $$ [$Hpkg $Hblob $Hbytes $Hpipe $Hw] as %e ⟨-, -, Hsaved⟩
    cases e
    case ok e =>
      try wp_auto
      wp_apply wp_publish_save_error π iprop(True) (receipt δ E accept digest finish) [] c0 mp pw
        (GoInterface.ok e) (by simp) $$ [$Hpkg $Hml $Hclose $Hsaved]
      try wp_auto
      iframe Hl
    try wp_auto
    ihave ⟨Hw, %hs0⟩ := save_advance π iprop(True) accept digest [] c0 .nil hp0 $$ Hsaved
    ihave HI : (∃ (xs : List SnapshotRespC) (started : Bool),
        ⌜Saved accept digest xs⌝ ∗ levelTok 0 ∗ cursor xs ∗
        writer π iprop(True) started (payload xs) : IProp GF) $$ [Hl Htok Hw]
    · iexists ([] ++ [c0]), true
      iframe %hs0 Hl Htok Hw
    wp_for_core
    icases HI with ⟨%xs, %started, %hs, Hl, Htok, Hw⟩
    try wp_auto
    simp only [decide_true, ↓reduceIte]
    try wp_auto
    wp_apply Hs $$ [$Hio $Hl $Htok] as %resp %err ⟨Hl, Hres⟩
    icases Hres with (⟨%he, %c, Htok, %hp, Hresp⟩ | ⟨%γ, #Hend⟩)
    · subst err
      try wp_auto
      iunfold snapshotRespRecv at Hresp
      icases Hresp with ⟨Hresp, -⟩
      wp_apply maintenance.save.wp_proof mp resp pw π iprop(True) (2 ^ 63) (fun _ => True)
        (onEOF iprop(False)) c (payload xs) started ⟨Nat.le_of_lt hp.1, fun _ => trivial⟩
        $$ [$Hpkg $Hresp $Hpipe $Hw] as %e ⟨-, Hsaved⟩
      cases e with
      | nil =>
        try wp_auto
        ihave ⟨Hw, %hs'⟩ := save_advance π iprop(True) accept digest xs c hs hp $$ Hsaved
        wp_for_post
        iframe
        simp only [named]
        iexists (xs ++ [c]), true
        iframe %hs' Hl Htok Hw
      | ok e =>
        try wp_auto
        wp_apply wp_publish_save_error π iprop(True) (receipt δ E accept digest finish) xs c mp pw
          (GoInterface.ok e) (by simp) $$ [$Hpkg $Hml $Hclose $Hsaved]
        try wp_auto
        wp_for_post
        try wp_auto
        iframe Hl
    · ihave #Hend' := recvEndWith.base finish _ E _ _ $$ Hend
      iunfold recvEnd at Hend'
      icases Hend' with ⟨%hne, -⟩
      cases err
      case nil => exact (hne rfl).elim
      rename_i ei
      try wp_auto
      wp_apply wp_publish_recvEnd (finish := finish) δ γ E accept digest π iprop(True) xs started mp pw (GoInterface.ok ei) hs
        $$ [$Hpkg $Hml $Hname $Hclose $Hw $Hend]
      try wp_auto
      wp_for_post
      try wp_auto
      iframe Hl
  try wp_auto
  rw [method_unfold (t := go.GoType.PointerType etcdserverpb.SnapshotResponse.ty) (m := go!"GetHeader")]
  wp_call
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  iStructNamed «$v1»
  ipersist ctx
  ipersist ReadCloser
  try wp_auto
  rw [method_unfold (t := go.GoType.PointerType etcdserverpb.SnapshotResponse.ty) (m := go!"GetVersion")]
  wp_call
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  iapply HΦ
  iframe Hlt
  ileft
  isplitr
  · ipureintro; rfl
  unfold versionedPipe
  iexists «$v1_ptr», first, ph, c0
  iframe «$r0» Hopt Hsend %hp0
  iunfold clientPipe
  iexists pr, π, δ
  iframe Hname Hread Hpos Hrc
  iframe ctx ReadCloser

end Perennial.EtcdGrove.backend.SnapshotPipe
