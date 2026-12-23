/- Snapshot stream termination on a measured pipe. -/
module
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.io.PipeExactLinked
public import Proof.go_etcd_io.etcd.client.v3.maintenance__save
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvSsHandler
public import Proof.errors.NewVar
public import Perennial.Proof.errors

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode io.PipeExact
open go_etcd_io.etcd.cache.v3 (statusErrOk grpcErrMethodsOk)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- A status error's Is can only succeed against another status error.
For a sentinel with no Is method this leaves only interface equality. -/
theorem maintenance.wp_Is_sentinel (e k : GoInterfaceOk)
    (hp : _root_.Perennial.errors.IsPointerError k)
    (hno : methodSet k.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ statusErrOk (GoInterface.ok e) }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #(GoInterface.ok e)))
        (Val #(GoInterface.ok k)))
    {{ (b : Bool), RET #b; ⌜b = true ↔ e = k⌝ }} := by
  iintro %Φ ⟨#Hinit, #Hse⟩ HΦ
  iunfold statusErrOk at Hse
  icases Hse $$ %e %rfl with ⟨-, %hleaf, #Hg, -, %hty⟩
  have ht : _root_.Perennial.errors.TreeTyped (· = GoInterface.ok e) (GoInterface.ok k) := by
    intro ii tii hS ht heq
    cases hS
    cases ht
    obtain ⟨T, l, hT, -⟩ := hp
    exact hty.1.2.2 T (heq.trans hT)
  ihave #Htree : _root_.Perennial.errors.errorIsTree (GF := GF) (· = GoInterface.ok e)
      (fun _ => False) (GoInterface.ok k) $$ []
  · iintro !> %ii %h
    cases h
    obtain ⟨-, hU1, hU2⟩ := hleaf
    unfold _root_.Perennial.errors.errorWalkNode
    simp only [hU1, hU2, ↓reduceIte]
    isplitl
    · by_cases hIs : methodSet e.ty !! go!"Is" = some (go.Signature [go.error] false [go.bool])
      · simp only [hIs, ↓reduceIte]
        unfold grpcErrMethodsOk
        icases Hg with ⟨-, HIs⟩
        ihave ⟨%hety, -, %s0, %c0, %m0, -, #HIs'⟩ := HIs $$ %hIs
        iintro !> %Ψ - HΨ
        iapply HIs' $$ %(GoInterface.ok k) %(m0 ++ [W8 0]) %Ψ []
        · iintro %tii %htt
          obtain ⟨h, ht'⟩ := htt
          cases h
          exact absurd (by rw [ht', ← hety]; exact hIs) hno
        inext
        iintro %b %hbt
        iapply HΨ
        ipureintro
        intro hb
        have hlen := congrArg List.length (hbt hb)
        simp at hlen
      · simp only [hIs, ↓reduceIte]
        ipureintro; intro h; cases h
    · ipureintro; intro _ h; cases h
  wp_apply +noauto _root_.Perennial.errors.wp_Is_tree _ _ (GoInterface.ok e) (GoInterface.ok k)
    (fun tii h => by cases h; exact hp) ht $$ [$Hinit $Htree] as %b ⟨-, %Hmatch, %Hsome⟩
  · ipureintro; rfl
  iapply HΦ
  ipureintro
  constructor
  · intro hb
    obtain ⟨ii, hii, hm⟩ := Hsome k rfl hp (by simp) hb
    rw [hii] at hm
    exact GoInterface.ok.inj (hm.resolve_right id)
  · intro heq
    subst e
    exact Hmatch k rfl hp rfl

def maintenanceLogger (m : Loc) : IProp GF :=
  iprop(∃ lg : Loc, m.[go_etcd_io.etcd.client.v3.maintenance, go!"lg"] ↦□ lg ∗ zapLoggerOk lg)

instance maintenanceLogger_persistent (m : Loc) : Persistent (maintenanceLogger (GF := GF) m) := by
  unfold maintenanceLogger; infer_instance

theorem maintenance.logAndCloseWithError.wp_proofPipe (m pw : Loc) (e : GoInterfaceOk)
    (F : GoInterface → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
    maintenanceLogger m ∗ statusErrOk (GoInterface.ok e) ∗
    closeWith ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩ (readErr F) ∗
    readErr F (GoInterface.ok e) }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"logAndCloseWithError")) (Val #(GoInterface.ok e))) (Val #pw))
  {{ RET #(); True }} := by
  wp_start as ⟨#Hml, #Hstatus, #Hclose, #Hread⟩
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
  iunfold closeWith at Hclose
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
    wp_apply Hclose $$ %(GoInterface.ok e) [$Hread]
    (try wp_auto)
    iapply HΦ; itrivial
  · wp_auto
    wp_apply client.zap.Logger.wp_Info lg _ _ $$ [$Hz $Hlg]
    (try wp_auto)
    wp_apply Hclose $$ %(GoInterface.ok e) [$Hread]
    (try wp_auto)
    iapply HΦ; itrivial


omit [go_etcd_io.etcd.client.v3.Assumptions] in
theorem maintenance.readErr_status (err : GoInterface) :
    statusErrOk (GF := GF) err ⊢ readErr statusErrOk err := by
  iintro #He
  unfold readErr io.errAt
  isplitr
  · iright; imodintro; iexact He
  cases err with
  | nil => ipureintro; exact _root_.Perennial.io.ptrTyped_nil
  | ok e =>
    iunfold statusErrOk at He
    icases He $$ %e %rfl with ⟨-, -, -, -, %hty⟩
    ipureintro
    intro i t hi ht
    cases hi
    exact hty.1.2.2 t ht

theorem maintenance.pipe_defaults :
    isPkgInit (PROP := IProp GF) pkg_id.io ⊢ defaults statusErrOk statusErrOk := by
  iintro #Hinit
  ihave #Hi := _root_.Perennial.io.isInit_access $$ Hinit
  icases Hi with ⟨-, -, -, -, #HEOF, -, -, -, -, #HCP, -⟩
  iunfold _root_.Perennial.errors.newVar at HEOF HCP
  icases HEOF with ⟨%x, #Hg, -, #HM⟩
  icases HCP with ⟨%y, #Hg', -, #HM'⟩
  ihave #Heof := errStr_statusErrOk x _ $$ HM
  ihave #Hclosed := errStr_statusErrOk y _ $$ HM'
  unfold defaults
  isplitr
  · iexists _
    iframe Hg'
    isplitr
    · imodintro
      unfold writeErr
      isplitr
      · ipureintro; simp [interface.mkOk]
      iframe Hclosed
      simp only [fmtErrorOkOrNil, interface.mkOk]
      iapply EtcdGrove.errorString_fmtErrorOk y _ $$ HM'
    iapply maintenance.readErr_status $$ Hclosed
  iexists _
  iframe Hg
  iapply maintenance.readErr_status $$ Heof


/-- Deposit T immediately (it can be True on the client). This lets the writer
close on a receive error even if the first response never arrived. -/
theorem maintenance.wp_snapshotPipe (T : IProp GF) (size : Nat)
    (image : List w8 → Prop) (hs : 0 < size) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ T }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw); ∃ γ,
      maintenance.save.pipe pw γ T size image statusErrOk ∗ writer γ T false [] ∗
      closeWith ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩ (readErr statusErrOk) ∗
      io.readerStream ⟨go.GoType.PointerType _root_.Perennial.io.PipeReader.ty, #pr⟩
        (reader γ T size image) (fun _ => statusErrOk) ∗ reader γ T size image [] ∗
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) }} := by
  iintro %Φ ⟨#Hio, Ht⟩ HΦ
  ihave #Hdef := maintenance.pipe_defaults $$ Hio
  iapply wp_fupd
  wp_apply wp_pipe_exact T size image statusErrOk statusErrOk hs
    $$ [$Hio $Hdef] as %pr %pw ⟨%γ, Hends⟩
  iunfold ends at Hends
  icases Hends with ⟨#Hwrite, Hw, #Hclose, #Hstream, Hdeposit⟩
  imod Hdeposit $$ Ht with ⟨Hr, #Hrc, -⟩
  iunfold reader at Hr
  icases Hr with ⟨Hcursor, #Hready, %hok⟩
  ihave ⟨-, #Hwc⟩ := Hclose $$ Hready
  imodintro
  iapply HΦ
  iexists γ
  unfold maintenance.save.pipe reader
  iframe Hwrite Hw Hwc Hstream Hcursor Hready Hrc
  ipureintro; exact hok

/-- Preserve the logger field alongside the original NewMaintenance postcondition. -/
theorem NewMaintenance.wp_snapshot [ExtSemantics clockExt] [ClockSemOk]
    [HasExt clockExt] [HasExt reflectExt] (c conn : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
    clientCoreAt c ∗ clientKVAtS c conn }}
    (App (Val (@! go_etcd_io.etcd.client.v3.NewMaintenance)) (Val #c))
  {{ (v : GoInterface), RET #v; ∃ mp : Loc, ⌜mp ≠ null ∧
      v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp⌝ ∗
    maintenanceLogger mp ∗ maintenanceObjS c mp conn }} := by
  wp_start as ⟨#Hc, #Hkv⟩
  iunfold clientCoreAt at Hc
  icases Hc with ⟨-, #Hlg, -, -, -⟩
  iunfold clientKVAtS at Hkv
  icases Hkv with ⟨%Hne, %sl, #Hconn, #Hcopts, #Hok⟩
  wp_auto
  wp_apply client.v3.Client.wp_GetLogger c $$ [Hlg] as %lg #Hzap
  · iexact Hlg
  wp_apply client.v3.wp_RetryMaintenanceClient c conn as %v ⟨%r, %Hv, #Hr⟩
  subst Hv
  wp_func_lits
  wp_auto
  ihave %Hmpn := typedPointsto_not_null $$ «$r0»
  iStructNamed «$r0»
  ipersist lg
  ipersist remote
  ipersist dial
  ipersist c
  simp only [decide_eq_false Hne]
  iapply wp_fupd
  wp_auto
  ipersist callOpts
  imodintro
  iapply HΦ
  iexists _
  isplitl []
  · ipureintro; exact ⟨Hmpn, rfl⟩
  isplitr
  · unfold maintenanceLogger
    iexists _; iframe lg Hzap
  iunfold maintenanceObjS
  iexists r, sl, _
  iframe remote Hr callOpts Hok dial
  iunfold maintenanceDial
  iintro !> %ep %Ψ Hlt Hep HΨ
  iunfold maintenanceEndpoint at Hep
  icases Hep with ⟨%cfg, %esl, %n, #Hrc, #Hcfg, #Hno, #Hab, #Hcr, #Heps, #Hesl, %Hp⟩
  wp_auto
  wp_apply client.v3.Client.wp_Dial c cfg GoInterface.nil esl ep GoInterface.nil (fun _ => iprop(True)) n
    $$ [$Hlt $Hrc $Hcfg $Hno $Hab $Hcr $Heps $Hesl] as %cc %err ⟨Hlt, Hres⟩
  · isplitr
    · ileft; ipureintro; rfl
    ipureintro; exact ⟨Hp.1, Or.inl rfl⟩
  icases Hres with (⟨%He, #Hcc, -⟩ | %He)
  · subst He
    wp_auto
    wp_apply client.v3.wp_RetryMaintenanceClient c cc as %v' ⟨%r', %Hv', #Hr'⟩
    subst Hv'
    ispecialize HΨ $$ %r' %cc
    iapply HΨ $$ %_ Hlt Hr' Hcc

    iunfold maintenanceCancel
    iintro %Φ' Hclose
    wp_auto
    wp_bind (App (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"Close")) (Val #()))
    iapply wp_wand $$ Hclose
    iintro %u ⟨%e, %Hu, Hdone⟩
    subst Hu
    wp_auto
    iexact Hdone
  exact False.elim (He.2 (by simpa using Hp.2))

end Perennial.EtcdGrove
end
