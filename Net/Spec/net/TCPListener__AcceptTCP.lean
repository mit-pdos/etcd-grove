/-
`t.AcceptTCP()` on this node's listener `t` (a `*TCPListener` with `lisAt t l x`) at `la` (`netLisOn`:
`la` a valid address or a wildcard, D21), called directly (go-chord's `TCPTransport.listen`; H5,
`notes/hub-requests.md`): Go's `TCPListener.AcceptTCP` (`tcpsock.go`, translated), the same as
`Listener.Accept.spec` (`Net/Spec/net/Listener__Accept.lean`) but for its result, the new `*TCPConn`
itself (`connAt`) instead of the `Conn` holding it: the extension's `Accept` (D7), by logically atomic
updates (opened only at the step that decides). A failure, by one over the listener's state (`netLis l
la o`), which it leaves as it was, gives the caller's `Qfail k`, `k` `closed` if the listener is closed
and `sys` if it is open, a nil `*TCPConn` and the `*OpError{Op: "accept", Source: nil, Addr: x}` of
its kind (`resErr`; a `sys` error's call `"accept4"`). Only if the listener is open, a connection `cn`
dialed to a valid address `a` the listener takes (`lisAccepts`) and pending there is taken out of
`a`'s pending set (`netPend`), by an update over the listener's state and that set which the caller
gives for every such `a`, and the call returns its acceptor's end (`connAt _ cn true a`) with `Qok a
cn`. Proved in `Net/Proof/net/TCPListener__AcceptTCP.lean`.
-/
module

public import Net.Proof.net.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev TCPListener.AcceptTCP.spec : Prop :=
  ∀ (t : Loc) (l : w64) (x : GoInterface) (la : GoString) (Qfail : NetErr → IProp GF)
    (Qok : GoString → Nat → IProp GF),
  {{ lisAt (GF := GF) t l x ∗ netLisOn (extLocalGS netExt (L := hG.goose_localGS)) l la ∗
      ((|={⊤,∅}=> ∃ o, netLis (extLocalGS netExt (L := hG.goose_localGS)) l la o ∗
          (netLis (extLocalGS netExt (L := hG.goose_localGS)) l la o ={∅,⊤}=∗
            Qfail (if o then .sys else .closed))) ∧
        ∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ -∗
          |={⊤,∅}=> ∃ o S, netLis (extLocalGS netExt (L := hG.goose_localGS)) l la o ∗
            netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a S ∗
            (⌜o = true⌝ -∗ ∀ cn, ⌜cn ∈ S⌝ -∗ netLis (extLocalGS netExt (L := hG.goose_localGS)) l la o -∗
              netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a (S \ {[cn]}) -∗
              netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ={∅,⊤}=∗ Qok a cn)) }}
    (App (Val #(methods (go.GoType.PointerType TCPListener.ty) go!"AcceptTCP" #t)) (Val #()))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
      (⌜err = interface.nil⌝ ∗ ∃ cn a la' ra', ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
        connAt (GF := GF) c cn true a la' ra' ∗ Qok a cn) ∨
      (⌜c = null⌝ ∗ ∃ k, Qfail k ∗
        resErr (some k) go!"accept" interface.nil x none (· = go!"accept4") err) }}

end spec

end net
end Perennial
