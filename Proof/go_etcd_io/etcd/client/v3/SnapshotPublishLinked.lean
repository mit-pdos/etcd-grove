/- The client goroutine only closes its writer with explicit, non-nil errors.
Holding back the default EOF rule lets us transmit a receipt on that error,
without a join and without certifying a partial save. -/
module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotEndLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std EtcdPb io.PipeExact
open go_etcd_io.etcd.cache.v3 (statusErrOk)
open _root_.Perennial.io (PipeReader PipeWriter pipe ErrClosedPipe)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- An explicit EOF must carry P. A reader-initiated close always reports
ErrClosedPipe to the writer, so P can be False on the writer's side. -/
def onEOF (P : IProp GF) (e : GoInterface) : IProp GF :=
  iprop(statusErrOk e ∗ □ (eofIs e -∗ P))

instance onEOF_persistent (P : IProp GF) (e : GoInterface) :
    Persistent (onEOF P e) := by unfold onEOF; infer_instance

theorem onEOF_readErr (P : IProp GF) (e : GoInterface) :
    onEOF P e ⊢ readErr (onEOF P) e := by
  iintro #H
  ihave #Ha := H
  iunfold onEOF at Ha
  icases Ha with ⟨#Hs, -⟩
  ihave #Hread := maintenance.readErr_status _ $$ Hs
  iunfold readErr at Hread
  iunfold io.errAt at Hread
  icases Hread with ⟨-, %ht⟩
  unfold readErr io.errAt
  isplitr
  · iright; imodintro; iexact H
  ipureintro; exact ht

variable [go_etcd_io.etcd.client.v3.Assumptions]

theorem closed_not_eof (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ globalAddr ErrClosedPipe ↦□ e ∗ eofIs e ⊢ False := by
  iintro ⟨#Hio, #Hclosed, #Heof⟩
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, #HE, -, -, -, -, #HC, -⟩
  iunfold _root_.Perennial.errors.newVar at HE HC
  icases HE with ⟨%x, #He, #Hxe, -⟩
  icases HC with ⟨%y, #Hc, #Hyc, -⟩
  ihave %hne := _root_.Perennial.errors.errorString_ne x y _ _ (by decide) $$ Hxe Hyc
  iunfold eofIs at Heof
  icombine Heof He gives %he
  icombine Hclosed Hc gives %hc
  have h := he.symm.trans hc
  unfold interface.mkOk at h
  injection h with h
  injection h with _ h
  exact (hne (go.intoVal_inj h)).elim

/-- There is no evidence for EOF in this initial state. -/
def unclosed (p : Loc) (π : Names) (T P : IProp GF) : IProp GF :=
  let D := errors p (onEOF iprop(False)) (onEOF P)
  iprop(D ∗ ∃ (done : GoChan) (γd : ChanNames),
      structFieldRef pipe go!"done" p ↦□ done ∗
      sync.isOnce (structFieldRef pipe go!"once" p)
        (ownBroadcastChan done γd iprop(ready π T ∗ D) .Pending)
        (ownBroadcastChan done γd iprop(ready π T ∗ D) .Done))

instance unclosed_persistent (p : Loc) (π : Names) (T P : IProp GF) :
    Persistent (unclosed p π T P) := by unfold unclosed; infer_instance

theorem init_unclosed (p : Loc) (π : Names) (T P : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗
    freshClose p π T (errors p (onEOF iprop(False)) (onEOF P)) ⊢ |={⊤}=> unclosed p π T P := by
  iintro ⟨#Hio, Hfresh⟩
  iunfold freshClose at Hfresh
  icases Hfresh with ⟨%dc, %γd, Hr, Hw, Ho, #Hd, Hpending⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Ha := maintenance.pipe_defaults $$ Hio
  iunfold defaults at Ha
  icases Ha with ⟨⟨%e, #Hc, #Hwe, -⟩, -⟩
  iunfold writeErr at Hwe
  icases Hwe with ⟨%hne, #Hfmt, #Hs⟩
  imod init_slot _ (writeErr (onEOF iprop(False))) $$ Hr with #Hr
  imod init_slot _ (readErr (onEOF P)) $$ Hw with #Hw
  imod sync.init_Once _ _
    (ownBroadcastChan dc γd iprop(ready π T ∗ errors p (onEOF iprop(False)) (onEOF P)) .Done) ⊤
    $$ [$Ho $Hpending] with #Honce
  imodintro
  unfold unclosed
  isplitr
  · unfold errors; iframe Hsync Hr Hw
    iexists e
    iframe Hc
    isplitr
    · imodintro; unfold writeErr onEOF
      iframe %hne Hfmt Hs
      iintro !> #Heof
      iapply closed_not_eof $$ [$Hio $Hc $Heof]
    iapply onEOF_readErr
    unfold onEOF
    iframe Hs
    iintro !> #Heof
    ihave %h := closed_not_eof e $$ [$Hio $Hc $Heof]
    exact h.elim
  iexists dc, γd
  iframe Hd Honce

theorem wp_closeRead_nil (p : Loc) (π : Names) (T P : IProp GF) :
  {{ unclosed p π T P ∗ ready π T }}
    (App (Val (p @!! go.GoType.PointerType pipe.ty @!! go!"closeRead")) (Val #GoInterface.nil))
  {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi⟩
  iunfold unclosed at Hcl
  icases Hcl with ⟨#HD, %done, %γd, #Hd, #Honce⟩
  ihave #Ha := HD
  iunfold errors at Ha
  icases Ha with ⟨#Hsync, #Hr, -, %e, #Hdef, #HE, -⟩
  wp_auto
  wp_apply onceError.Store.wp_proofExact $$ [$Hsync $Hr $HE]
  ipersist p
  wp_func_lits
  wp_apply sync.Once.wp_Do _ _ _ _ $$ [$Hsync $Honce] as -
  · imodintro
    iintro %Ψ Hpending HΨ
    wp_auto
    wp_apply wp_broadcast_chan_close $$ [$Hpending] as #Hdone
    · imodintro; iframe Hi HD
    iapply HΨ; iexact Hdone
  iapply HΦ; itrivial

theorem wp_closeWrite_some (p : Loc) (π : Names) (T P : IProp GF) (e : GoInterfaceOk) :
  {{ unclosed p π T P ∗ ready π T ∗ onEOF P (GoInterface.ok e) }}
    (App (Val (p @!! go.GoType.PointerType pipe.ty @!! go!"closeWrite")) (Val #(GoInterface.ok e)))
  {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi, #Herr⟩
  iunfold unclosed at Hcl
  icases Hcl with ⟨#HD, %done, %γd, #Hd, #Honce⟩
  ihave #Ha := HD
  iunfold errors at Ha
  icases Ha with ⟨#Hsync, -, #Hw, -⟩
  wp_auto
  wp_apply onceError.Store.wp_proofExact $$ [$Hsync $Hw]
  · imodintro; iapply onEOF_readErr $$ Herr
  ipersist p
  wp_func_lits
  wp_apply sync.Once.wp_Do _ _ _ _ $$ [$Hsync $Honce] as -
  · imodintro
    iintro %Ψ Hpending HΨ
    wp_auto
    wp_apply wp_broadcast_chan_close $$ [$Hpending] as #Hdone
    · imodintro; iframe Hi HD
    iapply HΨ; iexact Hdone
  iapply HΦ; itrivial

theorem wp_reader_close_nil (pr : Loc) (π : Names) (T P : IProp GF) :
  {{ unclosed (innerPipe pr) π T P ∗ ready π T }}
    (App (Val (pr @!! go.GoType.PointerType PipeReader.ty @!! go!"CloseWithError"))
      (Val #GoInterface.nil))
  {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi⟩
  wp_auto
  wp_apply wp_closeRead_nil $$ [$Hcl $Hi]
  iapply HΦ; itrivial

theorem wp_reader_close (pr : Loc) (π : Names) (T P : IProp GF) :
  {{ unclosed (innerPipe pr) π T P ∗ ready π T }}
    (App (Val (pr @!! go.GoType.PointerType PipeReader.ty @!! go!"Close")) (Val #()))
  {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi⟩
  wp_auto
  wp_apply wp_reader_close_nil $$ [$Hcl $Hi]
  iapply HΦ; itrivial

theorem wp_writer_close (pw : Loc) (π : Names) (T P : IProp GF) (e : GoInterfaceOk) :
  {{ unclosed (innerPipe (structFieldRef PipeWriter go!"r" pw)) π T P ∗
     ready π T ∗ onEOF P (GoInterface.ok e) }}
    (App (Val (pw @!! go.GoType.PointerType PipeWriter.ty @!! go!"CloseWithError"))
      (Val #(GoInterface.ok e)))
  {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi, #Herr⟩
  wp_auto
  wp_apply wp_closeWrite_some $$ [$Hcl $Hi $Herr]
  iapply HΦ; itrivial

/-- Only the operation called by logAndCloseWithError. A nil argument would
allow the Go fallback EOF, for which the writer has no evidence yet. -/
def explicitClose (pw : Loc) (P : IProp GF) : IProp GF :=
  iprop(□ ∀ e : GoInterfaceOk, {{ onEOF P (GoInterface.ok e) }}
    (App (Val (pw @!! go.GoType.PointerType PipeWriter.ty @!! go!"CloseWithError"))
      (Val #(GoInterface.ok e)))
    {{ RET #GoInterface.nil; True }})

instance explicitClose_persistent (pw : Loc) (P : IProp GF) :
    Persistent (explicitClose pw P) := by unfold explicitClose; infer_instance

theorem wp_pipe_publish (T P : IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ T }}
    (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
  {{ (pr pw : Loc), RET (PairV #pr #pw); ∃ π : Names,
      maintenance.save.pipe pw π T (2 ^ 63) (fun _ => True) (onEOF iprop(False)) ∗
      writer π T false [] ∗ explicitClose pw P ∗
      io.readerStream ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
        (reader π T (2 ^ 63) (fun _ => True)) (fun _ => onEOF P) ∗
      reader π T (2 ^ 63) (fun _ => True) [] ∗
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr) }} := by
  iintro %Φ ⟨#Hio, HT⟩ HΦ
  let E := onEOF (GF := GF) iprop(False)
  let F := onEOF P
  iapply wp_fupd
  wp_apply Pipe.wp_proofExact T (2 ^ 63) (fun _ => True) (fun p => errors p E F) (by decide)
    as %pr %pw ⟨%π, %heq, #Hchannels, #Hmu, Hfresh, Hw, Hdeposit⟩
  let p := innerPipe pr
  imod init_unclosed p π T P $$ [$Hio $Hfresh] with #Hclose
  ihave #Hwrite : writeSide p π T (2 ^ 63) (fun _ => True) (errors p E F) E $$ []
  · unfold writeSide writeCloseSpec
    iframe Hchannels Hmu
    imodintro
    iapply pipe.writeCloseError.wp_proofExact p E F
  ihave #Hread : readError p (errors p E F) F $$ []
  · unfold readError
    imodintro
    iapply pipe.readCloseError.wp_proofExact p E F
  ihave #Hexact := PipeReader.Read.wp_proofExact pr π T (2 ^ 63) (fun _ => True)
    (errors p E F) F $$ [$Hchannels $Hread]
  ihave #Hstream := io.exactStream_readerStream _ _ _ $$ Hexact
  imod Hdeposit $$ HT with Hr
  ihave #Hi : ready π T $$ [Hr]
  · iunfold reader at Hr
    icases Hr with ⟨-, $, -⟩
  unfold p innerPipe E F at *
  subst pr
  imodintro
  iapply HΦ
  iexists π
  iframe Hw Hstream Hr
  isplitr
  · unfold maintenance.save.pipe
    iapply PipeWriter.Write.wp_proofExact $$ [$Hio $Hwrite]
  isplitr
  · unfold explicitClose
    iintro !> %e %Ψ !> He HΨ
    iapply wp_writer_close _ π T P e $$ [$Hclose $Hi $He] HΨ
  unfold io.rcCloseOk
  iexists ⟨go.GoType.PointerType PipeReader.ty, #(structFieldRef PipeWriter go!"r" pw)⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Ψ !> - HΨ
  wp_apply wp_reader_close _ π T P $$ [$Hclose $Hi]
  iapply HΨ; ipureintro; rfl

theorem wp_log_explicit (m pw : Loc) (e : GoInterfaceOk)
    (P : IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
    maintenanceLogger m ∗
    explicitClose pw P ∗
    onEOF P (GoInterface.ok e) }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"logAndCloseWithError")) (Val #(GoInterface.ok e))) (Val #pw))
  {{ RET #(); True }} := by
  wp_start as ⟨#Hml, #Hclose, #Hread⟩
  ihave #H := Hread
  iunfold onEOF at H
  icases H with ⟨#Hstatus, -⟩
  iunfold maintenanceLogger at Hml
  icases Hml with ⟨%lg, #Hfield, #Hlg⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #HErr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hz : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, #HEOF, -⟩
  iunfold _root_.Perennial.errors.newVar at HEOF
  icases HEOF with ⟨%x, #Hg, -, -⟩
  iunfold explicitClose at Hclose
  wp_auto
  wp_apply maintenance.wp_Is_sentinel e _ (errorString_leaf x).1 (errorString_leaf x).2.2
    $$ [$HErr $Hstatus] as %b %Hb
  cases b
  · wp_auto
    wp_apply client.zap.wp_Error as %f -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply client.zap.Logger.wp_Warn lg _ _ $$ [$Hz $Hlg]
    (try wp_auto)
    wp_apply Hclose $$ %e [$Hread]
    (try wp_auto)
    iapply HΦ; itrivial
  · wp_auto
    wp_apply client.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
    (try wp_auto)
    wp_apply Hclose $$ %e [$Hread]
    (try wp_auto)
    iapply HΦ; itrivial


/-- The channel protocol is selected before io.Pipe returns its fresh cursor
name. Bind that name once to δ so that both sides refer to this same pipe. -/
def boundPipe (δ : GName) (π : Names) : IProp GF :=
  dghostVar δ DFrac.discard (some (π.bytes, π.loan, π.ticket))

instance boundPipe_persistent (δ : GName) (π : Names) :
    Persistent (boundPipe (GF := GF) δ π) := by unfold boundPipe; infer_instance

/-- A stream may also certify the response list on EOF after the first
response. Other streams retain their original receive contract. -/
abbrev Completion (GF : BundledGFunctors) :=
  Option (StreamNames → List SnapshotRespC → IProp GF)

abbrev recvEndWith (finish : Completion GF) (γ : StreamNames) (E : GoInterface → IProp GF)
    (xs : List SnapshotRespC) (err : GoInterface) : IProp GF :=
  match finish with
  | none => recvEnd γ E xs err
  | some f => iprop(recvEnd γ E xs err ∗ □ (eofIs err -∗ ⌜xs ≠ []⌝ -∗ f γ xs))

instance recvEndWith_persistent (finish : Completion GF) (γ : StreamNames)
    (E : GoInterface → IProp GF) (xs : List SnapshotRespC) (err : GoInterface) :
    Persistent (recvEndWith finish γ E xs err) := by
  cases finish <;> unfold recvEndWith <;> infer_instance

theorem recvEndWith.base (finish : Completion GF) (γ : StreamNames)
    (E : GoInterface → IProp GF) (xs : List SnapshotRespC) (err : GoInterface) :
    recvEndWith finish γ E xs err ⊢ recvEnd γ E xs err := by
  cases finish with
  | none => unfold recvEndWith; iintro H; iexact H
  | some _ => unfold recvEndWith; iintro ⟨H, -⟩; iexact H

/-- The pipe exists before the first successful Recv. The retry interceptor
may still replace the stream then. Name the stream that supplied the prefix
at close, when the writer can identify it. -/
def receipt (δ : GName) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (finish : Completion GF := none) : IProp GF :=
  iprop(∃ (γ : StreamNames) (π : Names) (xs : List SnapshotRespC) (err : GoInterface),
    boundPipe δ π ∗ ⌜Saved accept digest xs⌝ ∗ recvEndWith finish γ E xs err ∗ eofIs err ∗ sealed π (payload xs))

instance receipt_persistent (δ : GName) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (finish : Completion GF) :
    Persistent (receipt δ E accept digest finish) := by unfold receipt; infer_instance

/-- The initial resources split directly across the fork. The goroutine takes
the pipe writer, its empty cursor and explicitClose. The reading client keeps
readerStream, its own empty cursor and Close. Both can retain boundPipe. -/
theorem wp_pipe_receipt (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (T : IProp GF)
    (finish : Completion GF := none) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ T }}
    (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
  {{ (pr pw : Loc), RET (PairV #pr #pw); ∃ (π : Names) (δ : GName),
      boundPipe δ π ∗ maintenance.save.pipe pw π T (2 ^ 63) (fun _ => True) (onEOF iprop(False)) ∗
      writer π T false [] ∗ explicitClose pw (receipt δ E accept digest finish) ∗
      io.readerStream ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
        (reader π T (2 ^ 63) (fun _ => True)) (fun _ => onEOF (receipt δ E accept digest finish)) ∗
      reader π T (2 ^ 63) (fun _ => True) [] ∗
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr) }} := by
  iintro %Φ ⟨#Hio, HT⟩ HΦ
  imod dghostVar_alloc (none : Option (GName × GName × GName)) with ⟨%δ, Hname⟩
  iapply wp_fupd
  wp_apply wp_pipe_publish T (receipt δ E accept digest finish) $$ [$Hio $HT] as %pr %pw ⟨%π, Hends⟩
  imod dghostVar_update (some (π.bytes, π.loan, π.ticket)) δ none $$ Hname with Hname
  imod dghostVar_persist δ 1 (some (π.bytes, π.loan, π.ticket)) $$ Hname with #Hname
  imodintro
  iapply HΦ
  iexists π, δ
  unfold boundPipe
  iframe Hname Hends

/-- The Recv error path makes all saved bytes available to the reader
on EOF before executing CloseWithError. The fork needs no postcondition. -/
theorem wp_publish_recvEnd (δ : GName) (γ : StreamNames) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (π : Names) (T : IProp GF)
    (xs : List SnapshotRespC) (started : Bool) (m pw : Loc) (err : GoInterface)
    (hs : Saved accept digest xs)
    (finish : Completion GF := none) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ maintenanceLogger m ∗
    boundPipe δ π ∗ explicitClose pw (receipt δ E accept digest finish) ∗
    writer π T started (payload xs) ∗ recvEndWith finish γ E xs err }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"logAndCloseWithError")) (Val #err)) (Val #pw))
  {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hm, #Hbound, #Hclose, Hw, #Hend⟩ HΦ
  ihave #H := recvEndWith.base finish _ E _ _ $$ Hend
  iunfold recvEnd at H
  icases H with ⟨%hne, #He, -⟩
  cases err with
  | nil => exact absurd rfl hne
  | ok e =>
    imod seal_writer π T started (payload xs) $$ Hw with #Hsealed
    iapply (wp_log_explicit m pw e (receipt δ E accept digest finish)) $$ [] HΦ
    iframe Hpkg Hm Hclose
    unfold onEOF
    iframe He
    iintro !> #Heof
    unfold receipt
    iexists γ, π, xs, (GoInterface.ok e)
    iframe Hbound %hs Hend Heof Hsealed

/-- Even an error after all bytes of a blob were copied is not a completed
save. The reader can never mistake this end of the stream for EOF. -/
theorem wp_publish_save_error (π : Names) (T P : IProp GF) (xs : List SnapshotRespC)
    (c : SnapshotRespC) (m pw : Loc) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ maintenanceLogger m ∗
    explicitClose pw P ∗ maintenance.save.result π T (onEOF iprop(False)) (payload xs) c.blob err }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"logAndCloseWithError")) (Val #err)) (Val #pw))
  {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hm, #Hclose, Hres⟩ HΦ
  iunfold maintenance.save.result at Hres
  icases Hres with (⟨%hn, -⟩ | ⟨-, -, #He, -⟩)
  · exact absurd hn hne
  iunfold onEOF at He
  icases He with ⟨#Hs, #Hne⟩
  cases err with
  | nil => exact absurd rfl hne
  | ok e =>
    iapply (wp_log_explicit m pw e P) $$ [] HΦ
    iframe Hpkg Hm Hclose
    unfold onEOF
    iframe Hs
    iintro !> #Heof
    ihave %h := Hne $$ Heof
    exact h.elim

/-- On the reader side, compare the sealed writer cursor with the reader's
current cursor. This proof uses no state from the fork's continuation. -/
theorem receipt_agree (δ : GName) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (π : Names) (T : IProp GF)
    (file : List w8) (err : GoInterface)
    (finish : Completion GF := none) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.io -∗ boundPipe δ π -∗ eofIs err -∗
      io.errAt (fun _ => onEOF (receipt δ E accept digest finish)) file err -∗
      reader π T (2 ^ 63) (fun _ => True) file ={⊤}=∗
      reader π T (2 ^ 63) (fun _ => True) file ∗
        ∃ (γ : StreamNames) (xs : List SnapshotRespC), recvEndWith finish γ E xs err ∗
          ⌜file = payload xs ∧ Saved accept digest xs⌝ := by
  iintro #Hio #Hname #Heof #Herr Hr
  iunfold io.errAt at Herr
  icases Herr with ⟨(%hn | #Hok), -⟩
  · ihave #Ha := _root_.Perennial.io.eof_of_init $$ Hio
    iunfold _root_.Perennial.errors.newVar at Ha
    icases Ha with ⟨%x, #Hg, -⟩
    iunfold eofIs at Heof
    icombine Heof Hg gives %he
    subst err
    cases he
  iunfold onEOF at Hok
  icases Hok with ⟨-, #Hreceipt⟩
  ihave #Hres := Hreceipt $$ Heof
  iunfold receipt at Hres
  icases Hres with ⟨%γ, %π', %xs, %e, #Hname', %hs, #Hend, #Heof', #Hseal⟩
  iunfold boundPipe at Hname Hname'
  ihave %hname := dghostVar_agree _ _ _ _ _ $$ Hname Hname'
  have heq : π = π' := by
    cases π
    cases π'
    simp only [Option.some.injEq, Prod.mk.injEq] at hname
    obtain ⟨rfl, rfl, rfl⟩ := hname
    rfl
  subst π'
  iunfold eofIs at Heof Heof'
  icombine Heof Heof' gives %he
  subst e
  imod sealed_agree π T (payload xs) file $$ Hseal Hr with ⟨Hr, %hfile⟩
  imodintro
  iframe Hr
  iexists γ, xs
  iframe Hend
  ipureintro; exact ⟨hfile, hs⟩

end Perennial.EtcdGrove.backend.SnapshotPipe
