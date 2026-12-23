/- The client stream is opened before the pipe is allocated. A receive
or save error closes the writer. The caller keeps the matching reader. -/
module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotReadCloserLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb io.PipeExact
open go_etcd_io.etcd.api.v3 etcd_dist
open go_etcd_io.etcd.cache.v3 (statusErrOk)
open _root_.Perennial.io (PipeReader)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt]

/-- The cursor records the responses already returned by Recv. Before
that list is nonempty a retry may install a new physical stream. Every
successful step must extend the same saved prefix, and the final stream
must witness the whole prefix. -/
def receives (si : GoInterfaceOk) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF) (cursor : List SnapshotRespC → IProp GF)
    (finish : Completion GF := none) : IProp GF :=
  iprop(□ ∀ xs : List SnapshotRespC,
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ levelTok 0 ∗ cursor xs }}
      (App (Val #(methods si.ty go!"Recv" si.v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ c : SnapshotRespC,
        cursor (xs ++ [c]) ∗ ⌜Progress accept digest xs c⌝ ∗ snapshotRespRecv resp c) ∨
       (∃ γ : StreamNames, recvEndWith finish γ E xs err)) }})

def opened (st : GoInterface) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (E : GoInterface → IProp GF)
    (finish : Completion GF := none) : IProp GF :=
  iprop(∃ (si : GoInterfaceOk) (cursor : List SnapshotRespC → IProp GF),
    ⌜st = GoInterface.ok si⌝ ∗ receives si accept digest E cursor finish ∗ cursor [])

/-- A direct stream uses its own receive token throughout. -/
theorem opened_of_cli {Req : StreamMsg GF} (si : GoInterfaceOk) (γ : StreamNames)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (hok : Ok (levelTok 0)) :
    cliBidiStreamIs (GoInterface.ok si) γ Req pbSnapshotResponseS Up Md
      (fun _ _ => delivery γ accept digest) cd Ok E ∗
    cliRecvTok (Rep := pbSnapshotResponseS) γ [] ⊢ opened (GoInterface.ok si) accept digest E := by
  iintro ⟨#Hs, Htok⟩
  iunfold opened
  iexists si, (fun xs => cliRecvTok (Rep := pbSnapshotResponseS) γ xs)
  iframe Htok
  isplitr
  · ipureintro; rfl
  iunfold receives
  iintro !> %xs %Φ !> ⟨#Hio, Hl, Htok⟩ HΦ
  iapply (wp_snapshot_recv si γ accept digest Up Md cd Ok E xs (levelTok 0) hok) $$ [Hl Htok]
  · iframe Hio Hs Hl Htok
  inext
  iintro %resp %err ⟨Hl, Hres⟩
  iapply HΦ
  iframe Hl
  icases Hres with (⟨%he, %c, Htok, Hd, Hr⟩ | ⟨-, #Hend⟩)
  · ihave ⟨Htok, %hp⟩ := delivery_recv γ accept digest xs c $$ [Htok Hd]
    · iframe Htok Hd
    ileft
    iframe %he
    iexists c
    iframe Htok %hp Hr
  · iright
    iexists γ
    iexact Hend

def clientPipe (rc : Loc) (ci : GoInterfaceOk) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (E : GoInterface → IProp GF)
    (finish : Completion GF := none) : IProp GF :=
  iprop(∃ (pr : Loc) (π : Names) (δ : GName),
    rc.[go_etcd_io.etcd.client.v3.snapshotReadCloser, go!"ctx"] ↦□ (GoInterface.ok ci) ∗
    rc.[go_etcd_io.etcd.client.v3.snapshotReadCloser, go!"ReadCloser"] ↦□
      (interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr) ∗
    boundPipe δ π ∗
    io.readerStream ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
      (reader π iprop(True) (2 ^ 63) (fun _ => True)) (fun _ => onEOF (receipt δ E accept digest finish)) ∗
    reader π iprop(True) (2 ^ 63) (fun _ => True) [] ∗
    io.rcCloseOk (interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr))

theorem maintenance.Snapshot.wp_proofStream (mp conn : Loc) (nr : w64) (ci : GoInterfaceOk)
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
      go!"Snapshot")) (Val #(GoInterface.ok ci)))
  {{ (out err : GoInterface), RET (PairV #out #err); levelTok 0 ∗
    ((∃ rc : Loc, ⌜out = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.client.v3.snapshotReadCloser.ty) #rc ∧ err = GoInterface.nil⌝ ∗
      clientPipe rc ci accept digest E finish) ∨
    (⌜out = GoInterface.nil ∧ err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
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
  try wp_auto
  ipersist ss
  ipersist m
  ipersist pw
  wp_apply wp_fork_level0 $$ [Htok Hw]
  · iintro Hl
    try wp_auto
    ihave HI : (∃ (xs : List SnapshotRespC) (started : Bool),
        ⌜Saved accept digest xs⌝ ∗ levelTok 0 ∗ cursor xs ∗
        writer π iprop(True) started (payload xs) : IProp GF) $$ [Hl Htok Hw]
    · iexists [], false
      iframe Hl Htok
      simp only [payload, List.flatMap_nil]
      iframe Hw
      ipureintro; exact .nil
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
  wp_alloc rc as Hout
  iStructNamed Hout
  ipersist ctx
  ipersist ReadCloser
  try wp_auto
  iapply HΦ
  iframe Hlt
  ileft
  iexists rc
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iunfold clientPipe
  iexists pr, π, δ
  iframe Hname Hread Hpos Hrc
  iframe ctx ReadCloser


/-- Expose the read method on the very object returned to the caller.
The reader retains its receipt predicate when ContextError maps errors. -/
theorem clientPipe.reader_stream (rc : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (E : GoInterface → IProp GF)
    (finish : Completion GF := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ context.isContext ci cd ∗
        clientPipe rc ci accept digest E finish ⊢
      ∃ (π : Names) (δ : GName),
        boundPipe δ π ∗
        io.readerStream ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.snapshotReadCloser.ty, #rc⟩
          (reader π iprop(True) (2 ^ 63) (fun _ => True)) (fun _ => onEOF (receipt δ E accept digest finish)) ∗
        reader π iprop(True) (2 ^ 63) (fun _ => True) [] := by
  iintro ⟨#Hpkg, #Hctx, Hp⟩
  iunfold clientPipe at Hp
  icases Hp with ⟨%pr, %π, %δ, #Hcf, #Hrf, #Hname, #Hread, Hpos, -⟩
  iexists π, δ
  iframe Hname Hpos
  iapply snapshotReadCloser.Read.wp_proofStream rc pr ci cd _ _ $$ []
  iframe #

end Perennial.EtcdGrove.backend.SnapshotPipe
