/-
**The package fact of `go_etcd_io.etcd.pkg.v3.osutil`** (`osutilInit`; p2-su-start, 2026-12-25, `notes/real-startup-plan.md`). Its initializer's
proof is `InitLinked.lean` (`etc/gen-init.py`). Lean-first.

`interrupt_unix.go` keeps a list of handlers under `interruptRegisterMu`. When a signal arrives, the goroutine of `HandleInterrupts` copies the list under that
mutex, takes `interruptExitMu` for good, and calls each handler of its copy once. A handler may be good for one call only: etcd registers
`e.Close`, and a second `Close` panics. So:

* `handlersInv`: every handler registered so far, with the right to call it once (`handlerOnce`), or the token of whoever took them all;
* `exitTok`: that token. `interruptExitMu` guards it, and no code unlocks `interruptExitMu`, so one goroutine at most ever has it;
* `handlers_take`: with the token, a copy of the list gives the right to call each of its handlers.

**Signals.** `signalArrives` is what a goroutine knows when a signal has arrived. It is `False`: the trust-boundary axiom on `signal.Notify` for SIGINT and SIGTERM
(`os.signal.Notify.implOkQuietSigs`) says that nobody sends them, so nothing has to be proved of a handler. If signals are modelled one day,
it becomes `True` here, a caller of `RegisterInterruptHandler` then proves its handler, and the rest of this file stays.
-/
module
public import GeneratedProof.go_etcd_io.etcd.pkg.v3.osutil
public import Perennial.Proof.sync.Base
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.Token
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.PkgInit
public import Proof.go_uber_org.zap.PkgInit
public import Proof.os.PkgInit
public import Proof.os.signal.Base
public import Proof.syscall.PkgInit

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace go_etcd_io.etcd.pkg.v3.osutil
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- What a goroutine knows when SIGINT or SIGTERM has arrived (see the file header). -/
def signalArrives : IProp GF := iprop(False)

/-- **The right to call the handler `h` once**, if a signal arrives. -/
def handlerOnce (h : GoFunc) : IProp GF :=
  iprop(signalArrives -∗ WP (App (Val #h) (Val #())) {{ _v, True }})

/-- The token of `interruptExitMu`'s one holder. -/
def exitTok (γt : GName) : IProp GF := token γt

/-- `interruptRegisterMu`'s invariant: the list `hs` of handlers, in the variable. -/
def registerInv (γl : GName) : IProp GF :=
  iprop(∃ (sl : GoSlice) (hs : List GoFunc), globalAddr interruptHandlers ↦ sl ∗ sl ↦* hs ∗ ownSliceCap GoFunc sl (DFrac.own 1) ∗
    monoListAuthOwn γl (1 : Qp).half hs)

/-- See the file header. -/
def handlersInv (γl γt : GName) : IProp GF :=
  iprop(∃ hs : List GoFunc, monoListAuthOwn γl (1 : Qp).half hs ∗ (([∗list] h ∈ hs, handlerOnce h) ∨ exitTok γt))

def handlersN : Namespace := nroot.@"osutil.handlers"

/-- **`osutil`'s package fact** (see the file header). -/
def osutilInit : IProp GF :=
  iprop(∃ (γr γe : internal.sync.LockNames) (γl γt : GName),
    sync.isMutex γr (globalAddr interruptRegisterMu) (registerInv γl) ∗
    sync.isMutex γe (globalAddr interruptExitMu) (exitTok γt) ∗ inv handlersN (handlersInv γl γt))

instance osutilInit_persistent : Persistent (osutilInit (GF := GF)) := by
  unfold osutilInit; infer_instance

/-- No handler is asked anything today (see the file header). -/
theorem handlerOnce_quiet (h : GoFunc) : ⊢ handlerOnce (GF := GF) h := by
  unfold handlerOnce signalArrives
  iintro H
  iexfalso; iexact H

theorem authHalves (γl : GName) (hs : List GoFunc) :
    monoListAuthOwn (GF := GF) γl (1 : Qp).half hs ∗ monoListAuthOwn γl (1 : Qp).half hs ⊣⊢ monoListAuthOwn γl 1 hs := by
  have h := (monoListAuthOwn_fractional (GF := GF) γl hs).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact ⟨h.2, h.1⟩

/-- **A handler is added to the list**, with the right to call it. -/
theorem handlers_register (γl γt : GName) (hs : List GoFunc) (h : GoFunc) :
    ⊢ inv handlersN (handlersInv (GF := GF) γl γt) -∗ monoListAuthOwn γl (1 : Qp).half hs -∗ handlerOnce h ={⊤}=∗
      monoListAuthOwn γl (1 : Qp).half (hs ++ [h]) := by
  iintro #Hinv Ha Hh
  iinv Hinv with Hi Hclose
  all_goals try exact (show (↑handlersN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
  iunfold handlersInv at Hi
  icases Hi with ⟨%hs', >Ha', Hor⟩
  icases monoListAuthOwn_agree γl _ _ hs hs' $$ Ha Ha' with %he
  obtain ⟨-, rfl⟩ := he
  ihave Hf := (authHalves γl hs).1 $$ [Ha Ha']
  · iframe Ha; iexact Ha'
  imod monoListAuthOwn_update_app (γ := γl) [h] $$ Hf with ⟨Hf, -⟩
  icases (authHalves γl (hs ++ [h])).2 $$ Hf with ⟨Ha, Ha'⟩
  imod Hclose $$ [Ha' Hor Hh] with -
  · inext
    iunfold handlersInv
    iexists hs ++ [h]
    iframe Ha'
    icases Hor with (Hl | Ht)
    · ileft
      iapply BigSepL.bigSepL_snoc.2
      iframe Hl Hh
    · iright; iexact Ht
  imodintro
  iexact Ha

/-- **Who holds `interruptExitMu` may call each handler of a copy of the list once**: `HandleInterrupts`' use of the fact, whatever `signalArrives` is. -/
theorem handlers_take (γl γt : GName) (hs : List GoFunc) :
    ⊢ inv handlersN (handlersInv (GF := GF) γl γt) -∗ monoListLbOwn γl hs -∗ exitTok γt ={⊤}=∗ ▷ [∗list] h ∈ hs, handlerOnce h := by
  iintro #Hinv #Hlb Ht
  iinv Hinv with Hi Hclose
  all_goals try exact (show (↑handlersN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
  iunfold handlersInv at Hi
  icases Hi with ⟨%hs', >Ha', Hor⟩
  icases mono_list_auth_lb_valid γl _ hs' hs $$ Ha' Hlb with %he
  obtain ⟨-, rest, rfl⟩ := he
  icases Hor with (Hl | Ht2)
  · imod Hclose $$ [Ha' Ht] with -
    · inext
      iunfold handlersInv
      iexists hs ++ rest
      iframe Ha'
      iright; iexact Ht
    imodintro
    inext
    icases BigSepL.bigSepL_append.1 $$ Hl with ⟨Hl, -⟩
    iexact Hl
  · iunfold exitTok at Ht Ht2
    imod Ht2 with Ht2
    iexfalso
    iapply token_exclusive (GF := GF) γt $$ Ht Ht2

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil :=
  define_is_pkg_init osutilInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil :=
  build_get_is_pkg_init_wf

/-- The fact, read off the package's. -/
theorem osutilInit_of_pkgInit : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil ⊢ osutilInit :=
  isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil

end go_etcd_io.etcd.pkg.v3.osutil
end Perennial
