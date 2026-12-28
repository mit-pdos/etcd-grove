/- The maintenance transfer on the server. New, Write and Sum are a single
explicit input contract. The read transaction selects the committed image.
The generated handler and authorization wrapper are composed below. -/
module

public import Proof.go_uber_org.zap.Int
public import Proof.ReceiptTactics
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotAuthLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotAccessLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRestoreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHashLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotSendLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotErrorsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fillWithoutRevision
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotPipeLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
open io.PipeExact

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.errors.Assumptions] [_root_.Perennial.io.Assumptions]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem wp_readCond (p : Loc) (eof ueof : GoInterface) (r ys : List w8) (n : Nat) (err : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit pkg_id.errors ∗
      globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
      globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof ∗
      io.readFullRes (fun _ => readLeaf) eof ueof r ys n err ∗ p ↦ err }}
    (If (If (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (match err, interface.nil with
       | interface.nil, interface.nil => Val #true
       | (interface.ok i1), (interface.ok i2) =>
           if i1.ty = i2.ty then
             gl(CheckComparable i1.ty #() ;;
              GoOp GoEquals i1.ty glv((i1.v, i2.v)))
           else Val #false
       | _, _ => Val #false)) (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Val #p))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.error))) (App (Val (GoInstruction (GlobalVarAddr _root_.Perennial.io.EOF))) (Val #())))
  (App (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.errors.Is []))) (Val #())) (Var "$a0")) (Var "$a1"))))) (Val #false)) (App (Val (GoInstruction (GoUnOp GoNot go.bool))) (Let "$a0" (App (Val (GoInstruction (GoLoad go.error))) (Val #p))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.error))) (App (Val (GoInstruction (GlobalVarAddr _root_.Perennial.io.ErrUnexpectedEOF))) (Val #())))
  (App (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.errors.Is []))) (Val #())) (Var "$a0")) (Var "$a1"))))) (Val #false))
    {{ (bad : Bool), RET #bad; p ↦ err ∗
      (if bad then v3rpc.srvErrIs err else iprop(⌜err = interface.nil ∨ err = eof ∨ err = ueof⌝)) }} := by
  iintro %Φ ⟨#Hi, #Herrs, #Heof, #Hue, #Hr, Herr⟩ HΦ
  by_cases hn : err = interface.nil
  · subst err
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Herr
    ipureintro
    exact Or.inl trivial
  icases readFull_cases eof ueof r ys n err $$ [$Hi $Heof $Hue $Hr] with (%h | ⟨#Hs, Hc1, Hc2⟩)
  · exact False.elim (hn h)
  iunfold checks at Hc1 Hc2
  cases err with
  | nil => exact False.elim (hn rfl)
  | ok ei =>
    wp_auto
    wp_apply Hc1 $$ [$Herrs]
    by_cases h1 : GoInterface.ok ei = eof
    · rw [decide_eq_true h1]
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Herr
      ipureintro
      exact Or.inr (Or.inl h1)
    rw [decide_eq_false h1]
    wp_auto
    wp_apply Hc2 $$ [$Herrs]
    by_cases h2 : GoInterface.ok ei = ueof
    · rw [decide_eq_true h2]
      rw [show (!true) = false by rfl]
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Herr
      ipureintro
      exact Or.inr (Or.inr h2)
    rw [decide_eq_false h2]
    rw [show (!false) = true by rfl]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Herr
    iexact Hs

end Perennial.EtcdGrove.backend.SnapshotPipe

namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode EtcdPb
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc
open go_etcd_io.etcd.cache.v3 (srvErrOk)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [HasExt idIssueExt] [ThreadBoundLe GF (2 ^ 29)]

variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- The exact final response of the server's successful transfer. The
metadata is sampled for this response independently of the data frames. -/
def endsInTrailer (cid mid : w64) (digest : List w8 → List w8) (xs : List SnapshotRespC) : Prop :=
  ∃ (ys : List SnapshotRespC) (term leader : w64) (ver : GoString),
    xs = ys ++ [frame cid mid term leader (W64 0) (digest (payload ys)) ver]

omit [GooseExts] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [ExtSemantics clockExt] [ClockSemOk] in
theorem endsInTrailer.last {cid mid : w64} {digest : List w8 → List w8} {xs : List SnapshotRespC}
    (ht : endsInTrailer cid mid digest xs) (c : SnapshotRespC) (hc : xs.getLast? = some c) :
    c.remainingBytes = W64 0 := by
  obtain ⟨ys, term, leader, ver, rfl⟩ := ht
  simp at hc
  subst c
  rfl

/-- The send token records the queue even if the last Send raised an error.
A nil return also supplies the accepted image, its receipt and the trailer.
The receiver needs a separate argument that it observed this entire queue. -/
def transferEnd (sg : StreamNames) (cid mid : w64) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (err : GoInterface) : IProp GF :=
  iprop(∃ xs : List SnapshotRespC, srvSendTok (Rep := pbSnapshotResponseS) sg xs ∗
    ((⌜err ≠ GoInterface.nil⌝ ∗ failed sg err) ∨
      (⌜err = GoInterface.nil ∧ endsInTrailer cid mid digest xs⌝ ∗
        ∃ (D : Data) (T : Nat), ⧖ T ∗ ⌜accept D T ∧ RestoreInput D T digest (payload xs)⌝)))

/-- A registered observation may be refined by the backend's record
for the read transaction before any bytes are sent. -/
def acceptsSnapshot (γ : BNames) (P : BParams) (W Pk R : IProp GF)
    (Q : ObsQ) (accept : Data → Nat → Prop) : IProp GF :=
  iprop(obsWand γ P W Pk R Q ∗
    □ readObservation γ P W Pk Q (fun D => iprop(⌜obsAt P Q D → ∀ T, accept D T⌝)))

/-- `errors.ErrTooManyRequests` is an error `togRPCError` takes: the refusal of a request that finds every
slot taken. -/
theorem v3rpc.tooManyRequests_srvErrIs :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      ∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests ↦□
        GoInterface.ok e ∗ v3rpc.srvErrIs (GoInterface.ok e) := by
  iintro #Hp
  ihave #He : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ He
  icases Hei with ⟨-, #Hev, -⟩
  ihave #Hn := EtcdGrove.errorsNewVars_mem
    (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests)
    (m := go!"etcdserver: too many requests")
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) $$ Hev
  ihave #Hl := EtcdGrove.errVarLeaf_of_newVar _ _ $$ Hn
  iunfold EtcdGrove.errVarLeaf at Hl
  icases Hl with ⟨%e, #Hg, %hleaf, #Hm⟩
  iexists e
  iframe Hg
  iapply v3rpc.srvErrIs_of_applyErrIs _ (by exact nofun)
  iapply EtcdGrove.applyErrIs_leaf e hleaf $$ Hm

theorem maintenanceServer.Snapshot.wp_proofTransferEnd (ms r lg s b : Loc) (bg si ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (sg : StreamNames)
    (A : v3rpc.KVAns GF) (cid mid : w64)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : Data → IProp GF)
    (qo : Qp) (R : IProp GF)
    (Q : VData → GMap (GoString × GoString) GoString → Data → FkVals → Prop)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          hashState h [] ∗ hashWriteFull h hashState ∗ hashSum h hashState digest }})
    (hdigest : ∀ bs, (digest bs).length = 32)
    {Req : StreamMsg GF} (Up : Nat → Req.M → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        isPkgInit pkg_id.io ∗
        ms.[maintenanceServer, go!"lg"] ↦□ lg ∗ zapLoggerOk lg ∗ v3rpc.snapSlots ms ∗
        v3rpc.hdrIs (structFieldRef maintenanceServer go!"hdr" ms) s A cid mid ∗
        ms.[maintenanceServer, go!"bg"] ↦□ (GoInterface.ok bg) ∗
        □ getBackend bg b R ∗
        □ (⧗ 1 -∗ £ 1 -∗ R ={⊤}=∗ wbTok γ ∗ R) ∗
        isBackend γ P W Pk b Pr ∗ rdPool γ P b ∗ (levelTok 0 ∗ levelTok 1) ∗ bOpen γ qo ∗ R ∗
        □ (∀ rt : Loc, bF go!"readTx" b ↦□ rt -∗
          metaReadTxAny ⟨go.GoType.PointerType backend.readTx.ty, #rt⟩ (mvcc.bkRT γ P b qo)) ∗
        □ acceptsSnapshot γ P W Pk R Q accept ∗
        srvStreamIs (GoInterface.ok si) sg Req pbSnapshotResponseT.toStreamMsg Up (delivery sg accept digest) ci cd ∗
        srvSendTok (Rep := pbSnapshotResponseS) sg [] }}
      (App (App (Val (ms @!! go.GoType.PointerType maintenanceServer.ty @!! go!"Snapshot"))
        (Val #r)) (Val #(GoInterface.ok si)))
    {{ (err : GoInterface), RET #err; srvErrOk err ∗ (levelTok 0 ∗ levelTok 1) ∗ bOpen γ qo ∗ R ∗
        transferEnd sg cid mid accept digest err }} := by
  wp_start as ⟨#Hlg, #Hok, #Hsem, #Hh, #Hbg, #Hget, #Hcost,
    #HB, #Hrdp, ⟨Hth, Hl1⟩, Ho, HR, #Hmeta, #Hobs, #Hstream, Htok⟩
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  iunfold v3rpc.snapSlots at Hsem
  icases Hsem with ⟨%ch, %γch, #Hsemf, #Hbag⟩
  try wp_auto
  ihave #Hisch := is_bag_is_chan γch ch _ $$ Hbag
  wp_apply_core chan.wp_select_nonblocking
  isplit
  rotate_left
  · -- every slot is taken: the request is refused, with nothing sent
    try wp_auto
    ihave ⟨%tm, #Htm, #Htmerr⟩ := v3rpc.tooManyRequests_srvErrIs $$ Hpkg
    try wp_auto
    wp_apply v3rpc.togRPCError_plainCode v3rpc.errors.wp_Is v3rpc.errors.wp_IsDeadlineExceeded v3rpc.status.wp_Error _
      $$ [$Hpkg $Htmerr] as %e ⟨%hne, #He, #Hcode⟩
    try wp_auto
    iapply HΦ
    iframe He Hth Hl1 Ho HR
    iunfold transferEnd
    iexists []
    iframe Htok
    ileft
    isplitr
    · ipureintro; exact hne
    unfold failed
    iright
    iexists _
    iexact Hcode
  iapply BigAndL.bigAndL_cons.2
  isplit
  rotate_left
  · iapply BigAndL.bigAndL_nil.2
    itrivial
  simp only [chan.nonblockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γch, ()
  isplit
  · ipureintro; exact ⟨rfl, rfl⟩
  isplit
  · iexact Hisch
  unfold nonblockingSendAu
  isplit
  rotate_left
  · itrivial
  iapply bag_nb_send_au_now γch ch _ () _ $$ Hbag []
  · itrivial
  try wp_auto
  iunfold getBackend at Hget
  wp_apply +noauto Hget $$ [$HR] as HR
  wp_to_resolve
  wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
  iapply wp_go_step_receipt'
  case hv => exact isPanic_intoVal _
  inext
  iintro Htime Hlc
  iapply wp_value'
  iapply fupd_wp
  imod Hcost $$ Htime Hlc HR with ⟨Hwb, HR⟩
  imodintro
  try wp_auto
  wp_apply (lc := 1) backend.wp_ReadTx γ P W Pk Pr b $$ [$Hpkg2 $HB] as %rt #Hrtf
  ihave #Hany := Hmeta $$ %rt Hrtf
  imod rdTok_borrowL0 γ P b ⊤ CoPset.subseteq_top $$ [$Hrdp $Hth] with ⟨Hrd, Hloan⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hrd with Hrd
  ihave Hrt : mvcc.bkRT γ P b qo $$ [Hrd Ho]
  · iunfold mvcc.bkRT; iframe Hrd Ho
  wp_apply wp_readVersion _ (mvcc.bkRT γ P b qo) $$ [$Hpkg3 $Hany $Hrt] as %ver ⟨Hrt, Hver⟩
  -- Return the readTx slot immediately. The persistent pool for b.mu
  -- suffices when Snapshot opens the bbolt transaction.
  iunfold mvcc.bkRT at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  iunfold rdTok at Hrd
  icases Hrd with ⟨%rt', #Hrt', Hrmu, Hcrt, #Hbm⟩
  ihave Hrd : rdTok γ P b $$ [Hrmu Hcrt]
  · iunfold rdTok; iexists rt'; iframe Hrt' Hrmu Hcrt Hbm
  imod rdTok_giveBackL0 γ P b ⊤ CoPset.subseteq_top $$ [$Hloan $Hrd] with Hth
  try wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand_r (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
    ∃ vs : GoString, storageVersion_ptr ↦ vs ∗ ⌜versionOk vs⌝)))
  isplitl [storageVersion Hver ver]
  · wp_if_destruct
    · iframe
      ipureintro
      exact empty_version
    · icases Hver with (%hn | ⟨%x, %bs, #Hv, %hs⟩)
      · exact False.elim (Hif hn.1)
      try wp_auto
      wp_apply wp_renderVersion x hs as %hvs
      try wp_auto
      iframe
      ipureintro
      exact ⟨rfl, hvs⟩
  iintro %w ⟨%he, %vs, storageVersion, %hvs⟩
  subst he
  try wp_auto
  wp_apply Hget $$ [$HR] as HR
  try wp_auto
  -- Only bbolt's reader level goes into the transaction. The handler can
  -- be running below gRPC's reserved top level.
  ihave Hslot : iprop(levelTok 0 ∗ True) $$ [Hth]
  · iframe Hth
  iunfold acceptsSnapshot at Hobs
  icases Hobs with ⟨#Hwobs, #Hreadobs⟩
  iunfold obsWand at Hwobs
  wp_apply backend.Snapshot.wp_proofObserved iprop(True) iprop(True) (levelTok 1) sep_comm.1
    batchTxBuffered.wp_CommitCnt bbolt.DB.wp_Begin backend.zap.wp_Error backend.zap.Logger.wp_Fatal bbolt.Tx.wp_Size _root_.Perennial.time.wp_Now _root_.Perennial.time.wp_NewTicker _root_.Perennial.time.Ticker.wp_Stop _root_.Perennial.time.wp_Since backend.zap.wp_Duration backend.zap.wp_Int64 backend.go_humanize.wp_Bytes backend.zap.wp_String backend.zap.Logger.wp_Warn _root_.Perennial.time.Duration.wp_Seconds γ P W Pk Pr b qo R (fun D => ∀ T, accept D T) Q
    $$ [$Hpkg2 $HB $Ho $Hwb $Hslot $Hl1 $Hbm $HR $Hreadobs $Hwobs] as %sp %D ⟨Hs, Ho, Hl1, HR, -, %hQ⟩
  icases Hs with ⟨%sn, Hs⟩
  try wp_auto
  wp_apply wp_pipe sp D sn $$ [$Hpkg4 $Hs] as %pr %pw ⟨%T, %size, %π, #HT, %hsz, Hw, Hr⟩
  try wp_auto
  ipersist ms
  ipersist snap
  ipersist pw
  -- The new goroutine lends level 0 to the handler. It joins the rest
  -- of its token with the original slot recovered when Close rolls back.
  wp_apply wp_fork_tok
  iintro Hfresh
  icases threadTok_level0.1 $$ Hfresh with ⟨Hth, Hrest⟩
  isplitl [Hw Hrest]
  · wp_auto
    wp_apply wp_WriteTo sp pw D sn T size π $$ [$Hpkg2 $Hw] as %n %err ⟨Hsnp, #Hc, -⟩
    wp_apply snapshot.Close.wp_proofWith iprop(True) bbolt.Tx.wp_Rollback sp D sn
      $$ [$Hpkg2 $Hsnp] as ⟨Htok, -⟩
    iunfold io.rcCloseOk at Hc
    icases Hc with ⟨%ri, %hri, #Hclose⟩
    cases hri
    wp_apply wp_bag_receive γch ch _ $$ [$Hbag] as %_ -
    wp_apply Hclose as %err' %he
    ihave Hfull := threadTok_level0.2 $$ [$Htok $Hrest]
    iframe Hfull
  try wp_auto
  wp_apply hNew as %hi ⟨Hhash, #Hwrite, #Hsum⟩
  iunfold hashWriteFull at Hwrite
  iunfold hashSum at Hsum
  try wp_auto
  ihave ⟨Hr, %halign⟩ := reader_aligned sp pr D sn T size π $$ Hr
  wp_apply wp_Size sp pr D sn T size π $$ [$Hpkg2 $Hr] as %total ⟨%ht, #Hread, Hpos, #Hrc⟩
  try wp_auto
  wp_apply backend.go_humanize.wp_Bytes as %sz -
  try wp_auto
  imod machineClockLb_min with #Hmclk
  wp_apply (_root_.Perennial.time.wp_Now _) $$ [$Hmclk] as %start -
  try wp_auto
  wp_apply backend.zap.wp_Int64 as %f1 -
  wp_apply backend.zap.wp_String as %f2 -
  wp_apply backend.zap.wp_String as %f3 -
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  try iintro %logsl ⟨Hfields, -⟩
  try wp_auto
  wp_apply backend.zap.Logger.wp_Info lg $$ [$Hok]
  try wp_auto
  iunfold io.rcCloseOk at Hrc
  icases Hrc with ⟨%ri, %hri, #Hclose⟩
  cases hri
  ihave #Hinit := _root_.Perennial.io.isInit_access $$ Hpkg4
  icases Hinit with ⟨-, -, -, -, #H0, #H1, -⟩
  iunfold _root_.Perennial.errors.newVar at H0 H1
  icases H0 with ⟨%eof, #Heof, -⟩
  icases H1 with ⟨%ueof, #Hu, -⟩
  ipersist pr
  ipersist srv
  ipersist total
  ipersist storageVersion
  ipersist h
  ihave HI : (∃ (off : w64) (xs : List SnapshotRespC),
      ⌜Sent D T size vs total off xs⌝ ∗
      sent_ptr ↦ off ∗
      io.PipeExact.reader π (deposit sp D sn T) size (image D T) (payload xs) ∗
      hashState hi (payload xs) ∗
      srvSendTok (Rep := pbSnapshotResponseS) sg xs : IProp GF) $$ [sent Hpos Hhash Htok]
  · iexists (W64 0), []
    iframe sent Htok
    simp only [payload, List.flatMap_nil]
    iframe Hpos Hhash
    ipureintro
    exact Sent.start D T size vs total ht.1 halign hsz.1
  wp_for_core
  icases HI with ⟨%off, %xs, %hsent, sent, Hpos, Hhash, Htok⟩
  try wp_auto
  cleanup_bool_decide
  try wp_auto
  wp_if_destruct
  · wp_apply wp_slice_make2 (V := w8) (W64 32768) as %buf ⟨Hbuf, -⟩
    · ipureintro; decide
    try wp_auto
    wp_apply wp_ReadFull sp pr D sn T size π (payload xs) buf _ _ _
      hsz.2 (by rw [List.length_replicate]; decide) $$ [$Hpkg4 $Heof $Hu $Hread $Hpos $Hbuf]
      as %n %err ⟨%ys, %hlen, #Hres, Hbuf, Hpos⟩
    try wp_auto
    ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
    · iPkgInit
    wp_apply (wp_readCond err_ptr _ _ _ ys _ err) $$ [$Hpkg4 $Herrs $Heof $Hu $Hres $err] as %bad ⟨err, Hbad⟩
    cases bad <;> try wp_auto
    rotate_left
    · simp only [↓reduceIte]
      wp_apply v3rpc.togRPCError_plainCode v3rpc.errors.wp_Is v3rpc.errors.wp_IsDeadlineExceeded v3rpc.status.wp_Error err $$ [$Hpkg $Hbad] as %e ⟨%hne, #He, #Hcode⟩
      try wp_auto
      wp_for_post
      wp_apply Hclose as %ec -
      try wp_auto
      iapply HΦ
      iframe He Hth Hl1 Ho HR
      iunfold transferEnd
      iexists xs
      iframe Htok
      ileft; iframe %hne
      unfold failed
      iright
      iexists _
      iexact Hcode
    rcases hlen with ⟨hn, hbuf, hle, him⟩
    rw [List.length_replicate] at hbuf
    ihave %hwf := ownSlice_wf _ _ _ $$ Hbuf
    ihave %hbl := ownSlice_len _ _ _ $$ Hbuf
    rw [List.length_append, List.length_drop, List.length_replicate] at hbl
    have hlen : sint.Z buf.len = 32768 := by rw [Nat.add_sub_of_le hbuf] at hbl; word
    icases (ownSlice_split_all n buf _ _ ⟨by omega, by omega⟩).1 $$ Hbuf with ⟨Hy, -⟩
    have hny : sint.nat n = ys.length := by word
    isimp only [hny, List.take_left] at Hy
    have hsl : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧ sint.Z n ≤ sint.Z buf.cap := by word
    rw [ite_eq_left hsl]
    try wp_auto
    let v : go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse :=
      ⟨zeroValDef, «$v0_ptr», total - (off + n), slice.slice buf w8 (W64 0) n, vs, slice.nil, 0⟩
    wp_apply v3rpc.wp_fillSnapshotSend _ s A cid mid «$r0_ptr» v _ rfl hbuf hvs.1 (hvs.chunk _ hbuf)
      $$ [$Hpkg $Hh $«$r0» $Hy $«$v0»] as ⟨#Hy, %term, %leader, #Hresp⟩
    try wp_auto
    wp_apply Sent.wp_sendData si sg Up ci cd accept digest hsent «$r0_ptr» cid mid term leader n ys
      hvs hn hbuf hle him $$ [Htok] as %e ⟨-, Hsent⟩
    · iframe Hstream Htok
      simp only [v, frame]
      iexact Hresp
    try wp_auto
    iunfold sendResult at Hsent
    icases Hsent with (⟨%he, Htok⟩ | ⟨%he, #Her, -, %queue, -, Hqueue⟩)
    · obtain ⟨rfl, hs'⟩ := he
      try wp_auto
      try rw [ite_eq_left hsl]
      try wp_auto
      wp_apply Hwrite $$ [$Hy $Hhash] as ⟨-, Hhash⟩
      try wp_auto
      wp_for_post
      iframe
      simp only [named]
      iexists (off + n), (xs ++ [frame cid mid term leader (total - (off + n)) ys vs])
      iframe %hs' sent Htok
      simp only [payload, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, frame, List.append_nil]
      iframe Hpos Hhash
    · cases e with
      | nil => exact False.elim (he rfl)
      | ok ei =>
        try wp_auto
        wp_apply v3rpc.togRPCError_plainCode v3rpc.errors.wp_Is v3rpc.errors.wp_IsDeadlineExceeded v3rpc.status.wp_Error _ $$ [$Hpkg $Her] as %e ⟨%hne, #He, #Hcode⟩
        try wp_auto
        wp_for_post
        wp_apply Hclose as %ec -
        try wp_auto
        iapply HΦ
        iframe He Hth Hl1 Ho HR
        iunfold transferEnd
        iexists queue
        iframe Hqueue
        ileft; iframe %hne
        unfold failed
        iright
        iexists _
        iexact Hcode
  · have hdone : sint.Z (total - off) ≤ 0 := by word
    have hbound : (payload xs).length < 2 ^ 61 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hsent.bound hsz.2)
        (show bbolt.boltMaxMapSize < 2 ^ 61 by decide)
    ispecialize Hsum $$ %(payload xs) %hbound
    wp_apply Hsum $$ Hhash as %sha ⟨Hsha, -⟩
    try wp_auto
    wp_apply backend.zap.wp_Int64 as %f1 -
    wp_apply _root_.Perennial.EtcdGrove.zap.Int'.wp_proof as %f2 -
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    try iintro %_ ⟨_, -⟩
    try wp_auto
    wp_apply backend.zap.Logger.wp_Info lg $$ [$Hok]
    try wp_auto
    have hb : (digest (payload xs)).length ≤ 32 * 1024 := by rw [hdigest]; decide
    let v : go_etcd_io.etcd.api.v3.etcdserverpb.SnapshotResponse :=
      ⟨zeroValDef, «$v0_ptr», W64 0, sha, vs, slice.nil, 0⟩
    wp_apply v3rpc.wp_fillSnapshotSend _ s A cid mid «$r0_ptr» v _ rfl hb hvs.1 (hvs.chunk _ hb)
      $$ [$Hpkg $Hh $«$r0» $Hsha $«$v0»] as ⟨-, %term, %leader, #Hresp⟩
    try wp_auto
    wp_apply Sent.wp_sendTrailer si sg Up ci cd accept digest hsent «$r0_ptr» cid mid term leader
      hdone (hQ T) hdigest hvs $$ [Htok] as %err ⟨-, Hsent⟩
    · iframe Hstream Htok
      simp only [v, frame]
      iexact Hresp
    try wp_auto
    iunfold sendResult at Hsent
    icases Hsent with (⟨%he, Htok⟩ | ⟨%he, #Her, -, %queue, -, Hqueue⟩)
    · obtain ⟨rfl, hi⟩ := he
      try wp_auto
      wp_apply backend.zap.wp_Int64 as %f1 -
      wp_apply backend.zap.wp_String as %f2 -
      wp_apply (_root_.Perennial.time.wp_Since _) $$ [$Hmclk] as %d -
      wp_apply backend.zap.wp_Duration as %f3 -
      wp_apply backend.zap.wp_String as %f4 -
      wp_apply wp_slice_literal
      try (isplitr; (ipureintro; rfl))
      try iintro %_ ⟨_, -⟩
      try wp_auto
      wp_apply backend.zap.Logger.wp_Info lg $$ [$Hok]
      try wp_auto
      wp_apply Hclose as %ec -
      try wp_auto
      iapply HΦ
      iframe Hth Hl1 Ho HR
      isplitr
      · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
      iunfold transferEnd
      iexists (xs ++ [frame cid mid term leader (W64 0) (digest (payload xs)) vs])
      iframe Htok
      iright
      isplitr
      · ipureintro; exact ⟨rfl, xs, term, leader, vs, rfl⟩
      iexists D, T
      iframe HT
      ipureintro; exact ⟨hQ T, hi⟩
    · cases err with
      | nil => exact False.elim (he rfl)
      | ok ei =>
        try wp_auto
        wp_apply v3rpc.togRPCError_plainCode v3rpc.errors.wp_Is v3rpc.errors.wp_IsDeadlineExceeded v3rpc.status.wp_Error _ $$ [$Hpkg $Her] as %e ⟨%hne, #He, #Hcode⟩
        try wp_auto
        wp_apply Hclose as %ec -
        try wp_auto
        iapply HΦ
        iframe He Hth Hl1 Ho HR
        iunfold transferEnd
        iexists queue
        iframe Hqueue
        ileft; iframe %hne
        unfold failed
        iright
        iexists _
        iexact Hcode

/-- Hide the final queue for clients that need only the service resources. -/
theorem maintenanceServer_snapshot_service (ms lg s b : Loc) (bg : GoInterfaceOk)
    (A : v3rpc.KVAns GF) (cid mid : w64)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : Data → IProp GF)
    (qo : Qp) (R : IProp GF)
    (Q : VData → GMap (GoString × GoString) GoString → Data → FkVals → Prop)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          hashState h [] ∗ hashWriteFull h hashState ∗ hashSum h hashState digest }})
    (hdigest : ∀ bs, (digest bs).length = 32) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        isPkgInit pkg_id.io ∗
        ms.[maintenanceServer, go!"lg"] ↦□ lg ∗ zapLoggerOk lg ∗ v3rpc.snapSlots ms ∗
        v3rpc.hdrIs (structFieldRef maintenanceServer go!"hdr" ms) s A cid mid ∗
        ms.[maintenanceServer, go!"bg"] ↦□ (GoInterface.ok bg) ∗
        □ getBackend bg b R ∗
        □ (⧗ 1 -∗ £ 1 -∗ R ={⊤}=∗ wbTok γ ∗ R) ∗
        isBackend γ P W Pk b Pr ∗ rdPool γ P b ∗
        □ (∀ rt : Loc, bF go!"readTx" b ↦□ rt -∗
          metaReadTxAny ⟨go.GoType.PointerType backend.readTx.ty, #rt⟩ (mvcc.bkRT γ P b qo)) ∗
        □ acceptsSnapshot γ P W Pk R Q accept ⊢
      service ⟨go.GoType.PointerType maintenanceServer.ty, #ms⟩
        (iprop((levelTok 0 ∗ levelTok 1) ∗ bOpen γ qo ∗ R)) iprop(True) accept digest
        (fun sg => transferEnd sg cid mid accept digest GoInterface.nil) := by
  iintro ⟨#Hpkg, #Hbe, #Hsch, #Hio, #Hlg, #Hok, #Hsem, #Hh, #Hbg, #Hget, #Hcost, #HB, #Hrdp, #Hmeta, #Hobs⟩
  iunfold service
  iintro !> %sg %ci %cd %st %r %md !> %Φ ⟨⟨Hth, Hrt, HR⟩, -, -, #Hstream, Htok⟩ HΦ
  ihave #Hstream' := Hstream
  iunfold srvStreamIs at Hstream'
  icases Hstream' with ⟨%si, %hs, -⟩
  subst st
  iapply (maintenanceServer.Snapshot.wp_proofTransferEnd ms r lg s b bg si ci cd sg A cid mid
    γ P W Pk Pr qo R Q accept digest hashState hNew hdigest
    (Req := pbSnapshotRequestT.toStreamMsg) (fun _ _ => iprop(True)))
    $$ [Hth Hrt HR Htok]
  · iframe Hpkg Hbe Hsch Hio Hlg Hok Hsem Hh Hbg Hget Hcost HB Hrdp Hth Hrt HR Hmeta Hobs Hstream
    isimp only [srvSendTok] at Htok
    isimp only [srvSendTok]
    iexact Htok
  inext
  iintro %err ⟨He, Hth, Hrt, HR, Hend⟩
  iapply HΦ
  iframe He Hth Hrt HR
  cases err with
  | nil =>
    iright
    iframe Hend
    ipureintro; rfl
  | ok e =>
    iunfold transferEnd at Hend
    icases Hend with ⟨%xs, -, (Hfail | ⟨%he, -⟩)⟩
    · ileft; iexact Hfail
    · cases he.1

theorem maintenanceServer_is_maintenance :
    go.typeSetContains (go.GoType.PointerType maintenanceServer.ty)
      go_etcd_io.etcd.api.v3.etcdserverpb.MaintenanceServer.ty = true := by go_type_set

open go_etcd_io.etcd.server.v3.etcdserver.api
open go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

/-- Run the generated adapter, the registered admin check, and the transfer
on one raw stream. Only a request accepted by both preceding stages starts
the writer. The server pays for each commit from its own execution steps. -/
theorem wp_authenticated_snapshot (ms lg s b : Loc) (bg : GoInterfaceOk)
    (A : v3rpc.KVAns GF) (cid mid : w64)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : Data → IProp GF)
    (qo : Qp) (R : IProp GF)
    (Q : VData → GMap (GoString × GoString) GoString → Data → FkVals → Prop)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          hashState h [] ∗ hashWriteFull h hashState ∗ hashSum h hashState digest }})
    (hdigest : ∀ bs, (digest bs).length = 32)
    (p aa : Loc) (E : apply.AEnv GF) (n : Nat)
    (sg : StreamNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (st : GoInterface) (md : GrpcMd) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        isPkgInit pkg_id.io ∗
        ms.[maintenanceServer, go!"lg"] ↦□ lg ∗ zapLoggerOk lg ∗ v3rpc.snapSlots ms ∗
        v3rpc.hdrIs (structFieldRef maintenanceServer go!"hdr" ms) s A cid mid ∗
        ms.[maintenanceServer, go!"bg"] ↦□ (GoInterface.ok bg) ∗
        □ getBackend bg b R ∗
        □ (⧗ 1 -∗ £ 1 -∗ R ={⊤}=∗ wbTok γ ∗ R) ∗
        isBackend γ P W Pk b Pr ∗ rdPool γ P b ∗
        □ (∀ rt : Loc, bF go!"readTx" b ↦□ rt -∗
          metaReadTxAny ⟨go.GoType.PointerType backend.readTx.ty, #rt⟩ (mvcc.bkRT γ P b qo)) ∗
        □ acceptsSnapshot γ P W Pk R Q accept ∗
        v3rpc.amsIs p ms aa ∗ v3rpc.authAdminIs aa s E ∗ □ auth.authPubLbM E.authMode n ∗
        □ (R -∗ E.RD ∗ (E.RD -∗ R)) ∗
        (levelTok 0 ∗ levelTok 1) ∗ bOpen γ qo ∗ R ∗ metadata.ctxInMD ci md ∗
        srvRawStreamIsW st sg pbSnapshotRequestT.toStreamMsg pbSnapshotResponseT.toStreamMsg
          (fun _ _ => iprop(True)) (delivery sg accept digest) ci cd ∗
        srvRecvTok (Req := pbSnapshotRequestT.toStreamMsg) sg [] ∗
        srvSendTok (Rep := pbSnapshotResponseT.toStreamMsg) sg [] ∗ streamAuxTok sg }}
      (streamHandlerCall (@! etcdserverpb._Maintenance_Snapshot_Handler)
        #(GoInterface.ok ⟨go.GoType.PointerType authMaintenanceServer.ty, #p⟩) #st)
    {{ (err : GoInterface), RET #err; srvErrOk err ∗ ((levelTok 0 ∗ levelTok 1) ∗ bOpen γ qo ∗ R) ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ failed sg err) ∨
          (⌜err = GoInterface.nil⌝ ∗ transferEnd sg cid mid accept digest GoInterface.nil)) }} := by
  iintro %Φ ⟨#Hpb, #Hpkg, #Hbe, #Hsch, #Hio, #Hlg, #Hok, #Hsem, #Hh, #Hbg, #Hget, #Hcost, #HB, #Hrdp,
    #Hmeta, #Hobs, #Hams, #Haa, #Hlb, #Hborrow, Hth, Hrt, HR, Hmd, #Hraw, Hr, Hs, Ha⟩ HΦ
  ihave Hinner := maintenanceServer_snapshot_service ms lg s b bg A cid mid γ P W Pk Pr qo R Q
    accept digest hashState hNew hdigest $$ []
  · iframe Hpkg Hbe Hsch Hio Hlg Hok Hsem Hh Hbg Hget Hcost HB Hrdp Hmeta Hobs
  ihave Houter := auth_snapshot_service p ms aa s E n
    (iprop((levelTok 0 ∗ levelTok 1) ∗ bOpen γ qo ∗ R)) iprop(True) accept digest
        (fun sg => transferEnd sg cid mid accept digest GoInterface.nil) $$ [Hinner]
  · iframe Hpkg Hams Haa Hlb Hinner
    iintro !> ⟨Hth, Hrt, HR⟩
    ihave ⟨Hrd, Hback⟩ := Hborrow $$ HR
    iframe Hrd
    iintro Hrd
    iframe Hth Hrt
    iapply Hback $$ Hrd
  iapply (wp_dispatch ⟨go.GoType.PointerType authMaintenanceServer.ty, #p⟩
    (iprop((levelTok 0 ∗ levelTok 1) ∗ bOpen γ qo ∗ R)) iprop(True) accept digest
        (fun sg => transferEnd sg cid mid accept digest GoInterface.nil) sg ci cd st md
    authMaintenanceServer_is_maintenance) $$ [Houter Hth Hrt HR Hmd Hr Hs Ha] HΦ
  iframe Hpb Houter Hth Hrt HR Hmd Hraw Hr Hs Ha

end Perennial.EtcdGrove.backend.SnapshotPipe

namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb
open mvcc.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc
open go_etcd_io.etcd.cache.v3 (srvErrOk)
open go_etcd_io.etcd.server.v3.etcdserver.api
open go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- A restore that only replaces membership and the consistent index
preserves the same MVCC log and compaction state chosen at commit. -/
def validImage (D : Data) (_ : Nat) : Prop :=
  ∃ L c u, mvccImageOk D L c u ∧
    ∀ old removed peers, mvccImageOk (Restore.rewritten D old removed peers) L c u

def observesImage (d : mvcc.KBReal) (vd : VData)
    (_ : GMap (GoString × GoString) GoString) (_ : Data) (v : FkVals) : Prop :=
  ∀ D T, sData d.P D = vd → fkVals D = v → validImage D T

/-- The force-commit hook exposes projections of the database. Quantify
over all images with those projections until Snapshot supplies D. -/
theorem observesImage_of_commit (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (vd X : VData) (v : FkVals)
    (h : GMap (GoString × GoString) GoString) (a : Data) :
    □ mvccRegd (GF := GF) d ∗ mvccW d.gx ∗ viewAtD d.γB d.P vd X ∗ dlsOwn d.γB X ∗ fkdOwn d.γB v ⊢
      ⌜observesImage d vd h a v⌝ := by
  iintro ⟨#Hreg, Hw, Hva, Hdl, Hfk⟩
  unfold observesImage
  iapply BI.pure_forall.2
  iintro %D
  iapply BI.pure_forall.2
  iintro %T
  by_cases he : sData d.P D = vd ∧ fkVals D = v
  · obtain ⟨rfl, rfl⟩ := he
    ihave ⟨%L, %c, %u, #Himage, -⟩ := hcommit d D X $$ [$Hreg $Hw $Hva $Hdl $Hfk]
    ihave %hok := mvccImage_imageOk D L c u $$ Himage
    ihave %hrest : ⌜∀ old removed peers,
        mvccImageOk (Restore.rewritten D old removed peers) L c u⌝ $$ []
    · iapply BI.pure_forall.2
      iintro %old
      iapply BI.pure_forall.2
      iintro %removed
      iapply BI.pure_forall.2
      iintro %peers
      ihave Hr := Restore.mvccImage D old removed peers (L := L) (c := c) (u := u) $$ Himage
      iapply mvccImage_imageOk _ L c u $$ Hr
    ipureintro
    exact fun _ _ => ⟨L, c, u, hok, hrest⟩
  · ipureintro
    exact fun h1 h2 => absurd ⟨h1, h2⟩ he

/-- The same backend can be observed with the registered store's writer.
This persistent fact can be kept when the fractional share is returned. -/
def registeredBackend (d : mvcc.KBReal) : IProp GF :=
  iprop(□ mvccRegd (GF := GF) d ∗ ∃ (Pk : IProp GF) (Pr : Data → IProp GF),
    isBackend d.γB d.P (mvccW d.gx) Pk d.be Pr)

instance registeredBackend_persistent (d : mvcc.KBReal) :
    Persistent (registeredBackend (GF := GF) d) := by
  unfold registeredBackend; infer_instance

theorem registeredBackend_of_share (hbe : mvccBackend_isBackend.law (GF := GF))
    (γ : MvccName) (q : Qp) (d : mvcc.KBReal) (Pk : IProp GF) :
    □ mvccRegd (GF := GF) d ∗ mvccBackend γ q (etcdStorage d) Pk ⊢
      registeredBackend d ∗ mvccBackend γ q (etcdStorage d) Pk := by
  iintro ⟨#Hreg, Hshare⟩
  ihave #Hb := hbe γ q d Pk $$ Hshare
  icases Hb with ⟨%Pr, #HB⟩
  iframe Hshare
  iunfold registeredBackend
  iframe Hreg
  iexists Pk, Pr
  iexact HB

/-- The observation and the backend must use the same batch invariant.
Attempts may use different reader resources. -/
def observedBackend (d : mvcc.KBReal) (accept : Data → Nat → Prop) : IProp GF :=
  iprop(∃ (Pk : IProp GF) (Pr : Data → IProp GF) (Q : ObsQ),
    isBackend d.γB d.P (mvccW d.gx) Pk d.be Pr ∗
    □ (∀ R : IProp GF, □ acceptsSnapshot d.γB d.P (mvccW d.gx) Pk R Q accept))

instance observedBackend_persistent (d : mvcc.KBReal) (accept : Data → Nat → Prop) :
    Persistent (observedBackend (GF := GF) d accept) := by
  unfold observedBackend; infer_instance

theorem observedBackend_of_registered (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) :
    registeredBackend (GF := GF) d ⊢ observedBackend d validImage := by
  unfold registeredBackend observedBackend
  iintro ⟨#Hreg, %Pk, %Pr, #HB⟩
  iexists Pk, Pr, (observesImage d)
  iframe HB
  iintro !> %R !>
  unfold acceptsSnapshot
  isplitr
  · unfold obsWand
    iintro !> %vd %h %a %v %X - Hw - Hva Hdl - - Hfk
    iapply observesImage_of_commit hcommit d vd X v h a $$ [$Hreg $Hw $Hva $Hdl $Hfk]
  iintro !>
  unfold readObservation
  ileft
  iintro %D
  imodintro
  ipureintro; exact fun h T => h D T rfl rfl

variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [HasExt idIssueExt] [ThreadBoundLe GF (2 ^ 29)]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- Run the server against the backend observation selected at registration.
The same predicate appears in the stream and its completion. -/
theorem wp_snapshot_etcdServer (ms lg s : Loc) (d : mvcc.KBReal) (dq : DFrac) (γp : WTNames)
    (A : v3rpc.KVAns GF) (cid mid : w64) (qo : Qp)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          hashState h [] ∗ hashWriteFull h hashState ∗ hashSum h hashState digest }})
    (hdigest : ∀ bs, (digest bs).length = 32)
    (p aa : Loc) (E : apply.AEnv GF) (n : Nat)
    (sg : StreamNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (st : GoInterface) (md : GrpcMd) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        isPkgInit pkg_id.io ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ms.[maintenanceServer, go!"lg"] ↦□ lg ∗ zapLoggerOk lg ∗ v3rpc.snapSlots ms ∗
        v3rpc.hdrIs (structFieldRef maintenanceServer go!"hdr" ms) s A cid mid ∗
        ms.[maintenanceServer, go!"bg"] ↦□
          (GoInterface.ok ⟨go.GoType.PointerType EtcdServer.ty, #s⟩) ∗
        srvBeRO d ∗ srvWTPool E γp ∗
        observedBackend d accept ∗
        v3rpc.amsIs p ms aa ∗ v3rpc.authAdminIs aa s E ∗ □ auth.authPubLbM E.authMode n ∗
        (levelTok 0 ∗ levelTok 1) ∗ bOpen d.γB qo ∗ access s E d dq E.RD ∗
        metadata.ctxInMD ci md ∗
        srvRawStreamIsW st sg pbSnapshotRequestT.toStreamMsg pbSnapshotResponseT.toStreamMsg
          (fun _ _ => iprop(True)) (delivery sg accept digest) ci cd ∗
        srvRecvTok (Req := pbSnapshotRequestT.toStreamMsg) sg [] ∗
        srvSendTok (Rep := pbSnapshotResponseT.toStreamMsg) sg [] ∗ streamAuxTok sg }}
      (streamHandlerCall (@! etcdserverpb._Maintenance_Snapshot_Handler)
        #(GoInterface.ok ⟨go.GoType.PointerType authMaintenanceServer.ty, #p⟩) #st)
    {{ (err : GoInterface), RET #err; srvErrOk err ∗ ((levelTok 0 ∗ levelTok 1) ∗ bOpen d.γB qo ∗
        access s E d dq E.RD) ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ failed sg err) ∨
          (⌜err = GoInterface.nil⌝ ∗ transferEnd sg cid mid accept digest GoInterface.nil)) }} := by
  iintro %Φ ⟨#Hpb, #Hpkg, #Hbe, #Hsch, #Hio, #Hsrv, #Hlg, #Hok, #Hsem, #Hh, #Hbg, #Hro, #Hpool,
    #Hreg, #Hams, #Haa, #Hlb, Hth, Hrt, HR, Hmd, #Hraw, Hr, Hs, Ha⟩ HΦ
  ihave #Hcost : (□ (⧗ 1 -∗ £ 1 -∗ access s E d dq E.RD ={⊤}=∗
      wbTok d.γB ∗ access s E d dq E.RD) : IProp GF) $$ []
  · iintro !> Ht Hlc Hres
    iapply access_pay s E d dq E.RD γp $$ [Ht Hlc Hres]
    iframe Hpool Ht Hlc Hres
  ihave #Hget := getBackend_etcdServer s E d dq E.RD $$ Hsrv
  ihave ⟨%gx, %Pk0, %Pr0, -, #Hrdp, #Hmeta⟩ := access_meta d qo $$ []
  · iframe #
  iunfold observedBackend at Hreg
  icases Hreg with ⟨%Pk, %Pr, %Q, #HB, #Hobs⟩
  ihave #Haccept := Hobs $$ %(access s E d dq E.RD)
  iapply (wp_authenticated_snapshot ms lg s d.be ⟨go.GoType.PointerType EtcdServer.ty, #s⟩
    A cid mid d.γB d.P (mvcc.api.mvccW d.gx) Pk Pr qo (access s E d dq E.RD)
    Q accept digest hashState hNew hdigest p aa E n sg ci cd st md)
    $$ [Hth Hrt HR Hmd Hr Hs Ha] HΦ
  iframe Hpb Hpkg Hbe Hsch Hio Hlg Hok Hsem Hh Hbg Hget Hcost HB Hrdp Haccept Hmeta Hams Haa Hlb Hth Hrt HR Hmd Hraw Hr Hs Ha
  iintro !> Hres
  iunfold access at Hres
  icases Hres with ⟨Hbr, Hkey, Hrd⟩
  iframe Hrd
  iintro Hrd
  iunfold access
  iframe Hbr Hkey Hrd

end Perennial.EtcdGrove.backend.SnapshotPipe
