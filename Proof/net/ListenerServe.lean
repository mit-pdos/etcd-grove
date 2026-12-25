/-
**A listener that is served while another thread may close it** (#102 item 6, 2026-12-24). `http.Serve(l, h)` runs on a
goroutine of its own, and the program closes `l` from another: `l`'s state (`netLis`, open or closed) is then in an
invariant, not `Serve`'s own. Two sealed predicates (`@[no_expose]`) stand for it, with these laws and no other:

* `netListenerOpen_share`: an open listener (`netListenerOpen`, consumed) gives both;
* `netListenerClosable l a` (persistent): any thread may close `l`, any number of times (`wp_Close_closable`,
  `Proof/net/ListenerServeClose.lean`);
* `netListenerServe l a` (exclusive: `netListenerServe_excl`, the same file): the right to serve `l`, once; it gives
  `netListenerClosable` too (`netListenerServe_closable`).

**No other thread can `Accept` from a listener that is served, and this relies on the seal** (coordinator-E, #102
8024460968). `Serve`'s axiom (`ServerServe_implOk`, `Proof/net/http/AxiomsCore.lean`) is claimed only of such a listener. If
the bodies were visible, a program could make the invariant itself, keep it (it is persistent), build
`netListenerServe` from it by hand, and accept through it beside `Serve`. With the seal, `netListenerServe` comes only
from `netListenerOpen_share`, which takes the listener's exclusive `netLis` and gives nothing that opens it.
**Three things bypass the seal**: `import all` of this module; a file that is not a `module` importing it; and `import
all` of a file that itself does the first (`ListenerServeClose.lean`, `http/WitSrv.lean`). `etc/import-all.txt` names the
two files that may do the first, and nobody may do the others: `etc/import-all-check.py` (in the gates and CI) reads the
imports of every file and follows the chains. A law added here or there must give no access to `netLis`.

A second line, inside the seal: the closer's view of the state (`netLisCloser`) must be given back closed, which no
`Accept` can do; it limits who holds it, not who builds it.

**Why.** More than 2^20 - 1 goroutines waiting in `Accept` of one listener panic (go1.27.3
`internal/poll/fd_mutex.go:156-159`), which the net extension does not model (`GooseLang/Ext/Net/Impl.lean`, "Known
limitation"). With other threads accepting, or any number of `Serve` calls on one listener, it could be `Serve`'s own
`Accept` that panics. Hence also the right to serve is exclusive.
-/
module

public import Proof.net.InvNet
public import Perennial.Ghost.GhostVar

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std Iris.ProofMode Net

/-- The namespace of a shared listener's state, one per right to serve `γ`. -/
def netServeN (γ : GName) : Namespace := (nroot.@"net_listener_serve").@γ

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The state of the listener `lv` at `a`, for a thread that closes it** (persistent): it may be opened for one atomic
step, and is given back closed. -/
def netLisCloser (hL : NetLocalGS GF) (γ : GName) (lv : w64) (a : GoString) : IProp GF :=
  iprop(□ ∀ E : CoPset, ⌜(↑(netServeN γ) : CoPset) ⊆ E⌝ -∗ |={E, E \ ↑(netServeN γ)}=> ∃ o, netLis hL lv a o ∗
    (netLis hL lv a false ={E \ ↑(netServeN γ), E}=∗ True))

instance netLisCloser_persistent (hL : NetLocalGS GF) (γ : GName) (lv : w64) (a : GoString) :
    Persistent (netLisCloser hL γ lv a) := by
  unfold netLisCloser; infer_instance

/-- **The state of the listener `lv` at `a`, for the one server**: with the right to serve (`ghostVar γ 1 ()`), it may be
opened for one atomic step and is given back in any state (`Accept` leaves it, `Close` closes it), with the right. -/
def netLisServer (hL : NetLocalGS GF) (γ : GName) (lv : w64) (a : GoString) : IProp GF :=
  iprop(□ ∀ E : CoPset, ⌜(↑(netServeN γ) : CoPset) ⊆ E⌝ -∗ ghostVar γ 1 () ={E, E \ ↑(netServeN γ)}=∗
    ∃ o, netLis hL lv a o ∗ (∀ o', netLis hL lv a o' ={E \ ↑(netServeN γ), E}=∗ ghostVar γ 1 ()))

instance netLisServer_persistent (hL : NetLocalGS GF) (γ : GName) (lv : w64) (a : GoString) :
    Persistent (netLisServer hL γ lv a) := by
  unfold netLisServer; infer_instance

/-- **The listener `l` at `a` may be closed** (persistent), and only closed. Sealed (see the file header). -/
@[no_expose] def netListenerClosable (l : GoInterface) (a : GoString) : IProp GF :=
  iprop(∃ (_ : HasExt netExt) (t : Loc) (lv : w64) (x : GoInterface) (γ : GName),
    ⌜l = interface.mkOk (go.GoType.PointerType net.TCPListener.ty) #t⌝ ∗
    _root_.Perennial.net.lisAt (hG := hG) t lv x ∗
    netLisAt (extLocalGS netExt (L := hG.goose_localGS)) lv a ∗
    netLisCloser (extLocalGS netExt (L := hG.goose_localGS)) γ lv a)

instance netListenerClosable_persistent (l : GoInterface) (a : GoString) :
    Persistent (netListenerClosable (hG := hG) l a) := by
  unfold netListenerClosable; infer_instance

/-- **The right to serve the listener `l` at `a`, once**, whoever else may close it (exclusive). Sealed (see the file header):
`netListenerOpen`, its exclusive open `netLis lv a true` replaced by the server's and the closer's view of the state,
which may be closed already, and the right `ghostVar γ 1 ()`. -/
@[no_expose] def netListenerServe (l : GoInterface) (a : GoString) : IProp GF :=
  iprop(∃ (_ : HasExt netExt) (t : Loc) (lv : w64) (x : GoInterface) (γ : GName),
    ⌜l = interface.mkOk (go.GoType.PointerType net.TCPListener.ty) #t⌝ ∗
    _root_.Perennial.net.lisAt (hG := hG) t lv x ∗
    netLisAt (extLocalGS netExt (L := hG.goose_localGS)) lv a ∗
    netLisCloser (extLocalGS netExt (L := hG.goose_localGS)) γ lv a ∗
    netLisServer (extLocalGS netExt (L := hG.goose_localGS)) γ lv a ∗ ghostVar γ 1 ())

/-- **An open listener, shared**: the right to serve it, and the fact any thread closes it with. -/
theorem netListenerOpen_share (E : CoPset) (l : GoInterface) (a : GoString) :
    netListenerOpen (hG := hG) l a ⊢ |={E}=> netListenerServe (hG := hG) l a ∗ netListenerClosable (hG := hG) l a := by
  unfold netListenerOpen
  iintro ⟨%hX, %t, %lv, %x, %hl, #Hla, Hlis, #Hat⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γ, Hγ⟩
  imod inv_alloc (netServeN γ) E
    iprop(∃ o, netLis (extLocalGS netExt (L := hG.goose_localGS)) lv a o) $$ [Hlis] with #Hinv
  · inext; iexists true; iexact Hlis
  ihave #Hc : netLisCloser (extLocalGS netExt (L := hG.goose_localGS)) γ lv a $$ []
  · iunfold netLisCloser
    iintro !> %E' %hE
    imod inv_acc hE $$ Hinv with ⟨H, Hcl⟩
    icases H with ⟨%o, >H⟩
    imodintro
    iexists o
    iframe H
    iintro H
    iapply Hcl
    inext; iexists false; iexact H
  ihave #Hs : netLisServer (extLocalGS netExt (L := hG.goose_localGS)) γ lv a $$ []
  · iunfold netLisServer
    iintro !> %E' %hE Hγ
    imod inv_acc hE $$ Hinv with ⟨H, Hcl⟩
    icases H with ⟨%o, >H⟩
    imodintro
    iexists o
    iframe H
    iintro %o' H
    imod Hcl $$ [H] with -
    · inext; iexists o'; iexact H
    imodintro; iexact Hγ
  imodintro
  isplitl [Hγ]
  · iunfold netListenerServe
    iexists hX, t, lv, x, γ
    iframe Hla Hat Hc Hs Hγ
    ipureintro; exact hl
  · iunfold netListenerClosable
    iexists hX, t, lv, x, γ
    iframe Hla Hat Hc
    ipureintro; exact hl

/-- The right to serve a listener is also enough to close it. -/
theorem netListenerServe_closable (l : GoInterface) (a : GoString) :
    netListenerServe (hG := hG) l a ⊢ netListenerClosable (hG := hG) l a := by
  unfold netListenerServe netListenerClosable
  iintro ⟨%hX, %t, %lv, %x, %γ, %hl, #Hla, #Hat, #Hc, -⟩
  iexists hX, t, lv, x, γ
  iframe Hla Hat Hc
  ipureintro; exact hl

end defs

end EtcdGrove
end Perennial
