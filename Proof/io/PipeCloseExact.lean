/- The two pipe ends record errors under separate mutexes. A single sync.Once
closes done, broadcasting the receipt for the reader's deposit to both ends. -/
module

public import Proof.io.PipeChannels
public import Proof.io.PipeEnds
public import Proof.io.ReaderStream
public import Proof.io.Defs
public import Perennial.Proof.sync.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.io.PipeExact
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std
open _root_.Perennial.io (onceError pipe PipeReader PipeWriter ErrClosedPipe EOF)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.io.Assumptions]

def cell (a : Loc) (E : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ e : GoInterface, structFieldRef onceError go!"err" a ↦ e ∗
    (⌜e = GoInterface.nil⌝ ∨ □ E e))

def slot (a : Loc) (E : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef onceError go!"Mutex" a) (cell a E))

instance slot_persistent (a : Loc) (E : GoInterface → IProp GF) :
    Persistent (slot a E) := by unfold slot; infer_instance

theorem init_slot (a : Loc) (E : GoInterface → IProp GF) :
    a ↦ zero_val onceError ⊢ |={⊤}=> slot a E := by
  iintro Ha
  iStructNamed Ha
  imod sync.init_Mutex (cell a E) ⊤ _ $$ Mutex [err] with H
  · inext
    unfold cell
    iexists GoInterface.nil
    iframe err
    ileft; ipureintro; rfl
  imodintro; unfold slot; iexact H

theorem onceError.Load.wp_proofExact (a : Loc) (E : GoInterface → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ slot a E }}
      (App (Val (a @!! go.GoType.PointerType onceError.ty @!! go!"Load")) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜e = GoInterface.nil⌝ ∨ □ E e }} := by
  wp_start as #Ha
  iunfold slot at Ha
  icases Ha with ⟨%γ, #Hm⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hm] as ⟨Hl, Hc⟩
  iunfold cell at Hc
  icases Hc with ⟨%e, He, #HE⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hm $Hl He]
  · inext
    unfold cell
    iexists e; iframe He HE
  iapply HΦ; iexact HE

theorem onceError.Store.wp_proofExact (a : Loc) (E : GoInterface → IProp GF) (err : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ slot a E ∗ □ E err }}
      (App (Val (a @!! go.GoType.PointerType onceError.ty @!! go!"Store")) (Val #err))
    {{ RET #(); True }} := by
  wp_start as ⟨#Ha, #Hnew⟩
  iunfold slot at Ha
  icases Ha with ⟨%γ, #Hm⟩
  wp_apply wp_with_defer as %defer defer
  wp_apply sync.Mutex.wp_Lock $$ [$Hm] as ⟨Hl, Hc⟩
  iunfold cell at Hc
  icases Hc with ⟨%e, He, #HE⟩
  cases e
  all_goals
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hm $Hl He]
    · inext
      unfold cell
      iexists _
      iframe He
      first | iexact HE | (iright; imodintro; iexact Hnew)
    iapply HΦ; itrivial

def errors (p : Loc) (E F : GoInterface → IProp GF) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.sync ∗
    slot (structFieldRef pipe go!"rerr" p) (writeErr E) ∗
    slot (structFieldRef pipe go!"werr" p) (readErr F) ∗
    ∃ e : GoInterface, globalAddr ErrClosedPipe ↦□ e ∗ □ writeErr E e ∗ readErr F e)

instance errors_persistent (p : Loc) (E F : GoInterface → IProp GF) :
    Persistent (errors p E F) := by unfold errors; infer_instance

theorem pipe.writeCloseError.wp_proofExact (p : Loc) (E F : GoInterface → IProp GF) :
    {{ errors p E F }}
      (App (Val (p @!! go.GoType.PointerType pipe.ty @!! go!"writeCloseError")) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜e ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil e ∗ E e }} := by
  wp_start as #H
  iunfold errors at H
  icases H with ⟨#Hsync, #Hr, #Hw, %e, #Hdef, #HE, -⟩
  wp_auto
  wp_apply onceError.Load.wp_proofExact $$ [$Hsync $Hw] as %w -
  wp_apply onceError.Load.wp_proofExact $$ [$Hsync $Hr] as %r #Hr'
  cases w <;> cases r <;> wp_auto
  all_goals iapply HΦ
  all_goals unfold writeErr at *
  all_goals try iexact HE
  icases Hr' with (%h | #Hok)
  · cases h
  iexact Hok

theorem pipe.readCloseError.wp_proofExact (p : Loc) (E F : GoInterface → IProp GF) :
    {{ errors p E F }}
      (App (Val (p @!! go.GoType.PointerType pipe.ty @!! go!"readCloseError")) (Val #()))
    {{ (e : GoInterface), RET #e; io.errAt (fun _ => F) [] e }} := by
  wp_start as #H
  iunfold errors at H
  icases H with ⟨#Hsync, #Hr, #Hw, %e, #Hdef, -, #HF⟩
  wp_auto
  wp_apply onceError.Load.wp_proofExact $$ [$Hsync $Hr] as %r -
  wp_apply onceError.Load.wp_proofExact $$ [$Hsync $Hw] as %w #Hw'
  cases r <;> cases w <;> wp_auto
  all_goals iapply HΦ
  all_goals unfold readErr at *
  all_goals try iexact HF
  icases Hw' with (%h | #Hok)
  · cases h
  iexact Hok

def closeState (p : Loc) (γ : Names) (T : IProp GF) (E F : GoInterface → IProp GF) :
    IProp GF :=
  iprop(errors p E F ∗ (∃ e : GoInterface, globalAddr EOF ↦□ e ∗ readErr F e) ∗
    ∃ (done : GoChan) (γd : ChanNames),
      structFieldRef pipe go!"done" p ↦□ done ∗
      sync.isOnce (structFieldRef pipe go!"once" p)
        (ownBroadcastChan done γd iprop(ready γ T ∗ errors p E F) .Pending)
        (ownBroadcastChan done γd iprop(ready γ T ∗ errors p E F) .Done))

instance closeState_persistent (p : Loc) (γ : Names) (T : IProp GF)
    (E F : GoInterface → IProp GF) : Persistent (closeState p γ T E F) := by
  unfold closeState; infer_instance

theorem pipe.closeRead.wp_proofExact (p : Loc) (γ : Names) (T : IProp GF)
    (E F : GoInterface → IProp GF) (err : GoInterface) :
    {{ closeState p γ T E F ∗ ready γ T ∗ (⌜err = GoInterface.nil⌝ ∨ □ writeErr E err) }}
      (App (Val (p @!! go.GoType.PointerType pipe.ty @!! go!"closeRead")) (Val #err))
    {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi, #Herr⟩
  iunfold closeState at Hcl
  icases Hcl with ⟨#HD, -, %done, %γd, #Hd, #Honce⟩
  ihave #Ha := HD
  iunfold errors at Ha
  icases Ha with ⟨#Hsync, #Hr, -, %e, #Hdef, #HE, -⟩
  cases err
  all_goals
    wp_auto
    wp_apply onceError.Store.wp_proofExact $$ [$Hsync $Hr]
    · imodintro
      first | iexact HE | (icases Herr with (%he | #Hok) <;> first | cases he | iexact Hok)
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

theorem pipe.closeWrite.wp_proofExact (p : Loc) (γ : Names) (T : IProp GF)
    (E F : GoInterface → IProp GF) (err : GoInterface) :
    {{ closeState p γ T E F ∗ ready γ T ∗ readErr F err }}
      (App (Val (p @!! go.GoType.PointerType pipe.ty @!! go!"closeWrite")) (Val #err))
    {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi, #Herr⟩
  iunfold closeState at Hcl
  icases Hcl with ⟨#HD, ⟨%e, #Heof, #HF⟩, %done, %γd, #Hd, #Honce⟩
  ihave #Ha := HD
  iunfold errors at Ha
  icases Ha with ⟨#Hsync, -, #Hw, -⟩
  cases err
  all_goals
    wp_auto
    wp_apply onceError.Store.wp_proofExact $$ [$Hsync $Hw]
    · imodintro
      first | iexact HF | iexact Herr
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

theorem PipeReader.CloseWithError.wp_proofExact (pr : Loc) (γ : Names) (T : IProp GF)
    (E F : GoInterface → IProp GF) (err : GoInterface) :
    {{ closeState (structFieldRef PipeReader go!"pipe" pr) γ T E F ∗ ready γ T ∗
        (⌜err = GoInterface.nil⌝ ∨ □ writeErr E err) }}
      (App (Val (pr @!! go.GoType.PointerType PipeReader.ty @!! go!"CloseWithError")) (Val #err))
    {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi, #Herr⟩
  wp_auto
  wp_apply pipe.closeRead.wp_proofExact $$ [$Hcl $Hi $Herr]
  iapply HΦ; itrivial

theorem PipeReader.Close.wp_proofExact (pr : Loc) (γ : Names) (T : IProp GF)
    (E F : GoInterface → IProp GF) :
    {{ closeState (structFieldRef PipeReader go!"pipe" pr) γ T E F ∗ ready γ T }}
      (App (Val (pr @!! go.GoType.PointerType PipeReader.ty @!! go!"Close")) (Val #()))
    {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi⟩
  wp_auto
  wp_apply PipeReader.CloseWithError.wp_proofExact $$ [$Hcl $Hi]
  · ileft; ipureintro; rfl
  iapply HΦ; itrivial

theorem PipeWriter.CloseWithError.wp_proofExact (pw : Loc) (γ : Names) (T : IProp GF)
    (E F : GoInterface → IProp GF) (err : GoInterface) :
    {{ closeState (structFieldRef PipeReader go!"pipe" (structFieldRef PipeWriter go!"r" pw))
        γ T E F ∗ ready γ T ∗ readErr F err }}
      (App (Val (pw @!! go.GoType.PointerType PipeWriter.ty @!! go!"CloseWithError")) (Val #err))
    {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi, #Herr⟩
  wp_auto
  wp_apply pipe.closeWrite.wp_proofExact $$ [$Hcl $Hi $Herr]
  iapply HΦ; itrivial

theorem PipeWriter.Close.wp_proofExact (pw : Loc) (γ : Names) (T : IProp GF)
    (E F : GoInterface → IProp GF) :
    {{ closeState (structFieldRef PipeReader go!"pipe" (structFieldRef PipeWriter go!"r" pw))
        γ T E F ∗ ready γ T }}
      (App (Val (pw @!! go.GoType.PointerType PipeWriter.ty @!! go!"Close")) (Val #()))
    {{ RET #GoInterface.nil; True }} := by
  wp_start as ⟨#Hcl, #Hi⟩
  wp_auto
  wp_apply PipeWriter.CloseWithError.wp_proofExact $$ [$Hcl $Hi]
  · iapply io.errAt_nil
  iapply HΦ; itrivial

/-- The pending permission for done goes to sync.Once. Both mutexes start
with an empty error cell. -/
theorem init_closeState (p : Loc) (γ : Names) (T : IProp GF) (E F : GoInterface → IProp GF)
    (done : GoChan) (γd : ChanNames) :
    isPkgInit (PROP := IProp GF) pkg_id.sync ∗ defaults E F ∗
    structFieldRef pipe go!"rerr" p ↦ zero_val onceError ∗
    structFieldRef pipe go!"werr" p ↦ zero_val onceError ∗
    structFieldRef pipe go!"once" p ↦ zero_val sync.Once ∗
    structFieldRef pipe go!"done" p ↦□ done ∗
    ownBroadcastChan done γd iprop(ready γ T ∗ errors p E F) .Pending ⊢
      |={⊤}=> closeState p γ T E F := by
  unfold defaults
  iintro ⟨#Hsync, ⟨#Hdef, #Heof⟩, Hr, Hw, Ho, #Hd, Hpending⟩
  imod init_slot _ (writeErr E) $$ Hr with #Hr
  imod init_slot _ (readErr F) $$ Hw with #Hw
  imod sync.init_Once _ _
    (ownBroadcastChan done γd iprop(ready γ T ∗ errors p E F) .Done) ⊤
    $$ [$Ho $Hpending] with #Honce
  imodintro
  unfold closeState
  isplitr
  · unfold errors; iframe Hsync Hr Hw Hdef
  iframe Heof
  iexists done, γd
  iframe Hd Honce

theorem reader_close_ok (pr : Loc) (γ : Names) (T : IProp GF) (E F : GoInterface → IProp GF) :
    closeState (structFieldRef PipeReader go!"pipe" pr) γ T E F ∗ ready γ T ⊢
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr) := by
  iintro ⟨#Hcl, #Hi⟩
  unfold io.rcCloseOk
  iexists ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply PipeReader.Close.wp_proofExact pr γ T E F $$ [$Hcl $Hi]
  iapply HΦ; ipureintro; rfl

end Perennial.EtcdGrove.io.PipeExact
