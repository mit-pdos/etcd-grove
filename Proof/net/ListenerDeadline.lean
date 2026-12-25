/-
**Connections whose read deadline fails only for good** (`connDeadlineFinal`), for etcd's `timeoutConn`
(`client/pkg/transport/timeout_conn.go`): its `Read` sets the wrapped connection's read deadline and, if that fails, returns the
error without keeping it, so the next `Read` tries again. The connection's contract (`Proof/net/ListenerOk.lean`) wants no byte then.

A `*net.TCPConn` has it (`connAt_connDeadlineFinal`, `Proof/net/ListenerTcpLinked.lean`): its deadline calls fail only once
it is closed, and then it reads nothing. A connection that promotes the methods of one that has it does too (`connDeadlineFinal_fwd`).
**Go's `net.Conn` does not promise it**, and the contract of a listener does not ask it
(`nonissues/etcd-timeoutconn-deadline-error-not-kept.md`).

`tcpAcceptedFinal` and `netAcceptedFinal` are `tcpAccepted` and `netAccepted` with it.
-/
module

public import Proof.net.ListenerFwd

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The method `m(t time.Time) error` of `ii` (`SetReadDeadline`, `SetDeadline`) as `rdlMethodOk` says; and if it returns an error, the
reader's state is as after the end from then on, whatever it was: no `Read` returns a byte. -/
def rdlFinalOk (ii : GoInterfaceOk) (D : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) (m : GoString) : IProp GF :=
  iprop(□ ∀ (k : Nat) (tm : time.Time), {{ D k }} (App (Val #(methods ii.ty m ii.v)) (Val #tm))
    {{ (err : GoInterface), RET #err; D (k + 1) ∗ connErrOrNil err ∗
        (⌜err = interface.nil⌝ ∨ □ ∀ st R, Rd st R -∗ Rd .ended R) }})

instance rdlFinalOk_persistent (ii : GoInterfaceOk) (D : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) (m : GoString) :
    Persistent (rdlFinalOk ii D Rd m) := by
  unfold rdlFinalOk; infer_instance

/-- **Once `SetReadDeadline` or `SetDeadline` has returned an error, no `Read` of the connection `ii` returns a byte.** `D`
and `Rd` are the connection's right to set its read deadline and its reader's state (`connMethodsOk`). True of a `*net.TCPConn` and of the
wrappers that promote its methods; Go's `net.Conn` does not promise it (the file header). -/
def connDeadlineFinal (ii : GoInterfaceOk) (D : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) : IProp GF :=
  iprop(rdlFinalOk ii D Rd go!"SetDeadline" ∗ rdlFinalOk ii D Rd go!"SetReadDeadline")

instance connDeadlineFinal_persistent (ii : GoInterfaceOk) (D : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    Persistent (connDeadlineFinal ii D Rd) := by
  unfold connDeadlineFinal; infer_instance

theorem rdlFinalOk_methodOk (ii : GoInterfaceOk) (D : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) (m : GoString) :
    rdlFinalOk ii D Rd m ⊢ rdlMethodOk ii D m := by
  unfold rdlFinalOk rdlMethodOk
  iintro #H !> %k %tm !> %Φ HD HΦ
  iapply H $$ %k %tm HD
  iintro !> %err ⟨HD, #He, -⟩
  iapply HΦ
  iframe HD He

variable [π : NetProtoGS]

theorem connDeadlineFinal_fwd (ii' ii : GoInterfaceOk) (D : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    methodFwd ii' ii go!"SetDeadline" ∗ methodFwd ii' ii go!"SetReadDeadline" ∗ connDeadlineFinal ii D Rd ⊢
      connDeadlineFinal ii' D Rd := by
  unfold methodFwd connDeadlineFinal rdlFinalOk
  iintro ⟨#F1, #F2, #H1, #H2⟩
  isplit
  · iintro !> %k %tm !> %Φ HP HΦ
    iapply F1 $$ %_ %_ %(isPanic_intoVal _)
    iapply H1 $$ %k %tm HP HΦ
  · iintro !> %k %tm !> %Φ HP HΦ
    iapply F2 $$ %_ %_ %(isPanic_intoVal _)
    iapply H2 $$ %k %tm HP HΦ

/-- `netConnOk`, the connection `connDeadlineFinal`. -/
def netConnFinalOk (c : GoInterface) (cn : Nat) (P Q : Proto GF) : IProp GF :=
  iprop(∃ (ii : GoInterfaceOk) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF), ⌜c = GoInterface.ok ii⌝ ∗
    connMethodsOk ii cn P Q D S Rd ∗ connDeadlineFinal ii D Rd ∗ D 0 ∗ Rd .live [] ∗
    sendTok (Gg := hG.goose_globalGS) cn true Q [] ∗ connFresh (Gg := hG.goose_globalGS) cn true)

/-- `netAccepted`, the connection `connDeadlineFinal`. -/
def netAcceptedFinal (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ∗ netConnFinalOk c cn (P a) (Q a))

/-- `tcpAccepted`, the connection `connDeadlineFinal`: what the `*net.TCPListener` accepts. -/
def tcpAcceptedFinal (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat) (t : Loc) (x y : GoInterface), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    ⌜c = interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t⌝ ∗ net.connAt (GF := GF) t cn true a x y ∗
    netConnFinalOk c cn (P a) (Q a))

theorem netConnFinalOk_plain (c : GoInterface) (cn : Nat) (P Q : Proto GF) : netConnFinalOk c cn P Q ⊢ netConnOk c cn P Q := by
  unfold netConnFinalOk netConnOk
  iintro ⟨%ii, %D, %S, %Rd, %h, #Hm, -, HD, HR, Hs, Hf⟩
  iexists ii, D, S, Rd
  iframe Hm HD HR Hs Hf
  ipureintro; exact h

theorem netAcceptedFinal_plain (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) :
    netAcceptedFinal la P Q c ⊢ netAccepted la P Q c := by
  unfold netAcceptedFinal netAccepted
  iintro ⟨%a, %cn, %ha, #Hat, Hc⟩
  iexists a, cn
  iframe Hat
  isplitr
  · ipureintro; exact ha
  iapply netConnFinalOk_plain $$ Hc

theorem tcpAcceptedFinal_plain (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) :
    tcpAcceptedFinal la P Q c ⊢ tcpAccepted la P Q c := by
  unfold tcpAcceptedFinal tcpAccepted
  iintro ⟨%a, %cn, %t, %x, %y, %ha, %hc, #Hat, Hc⟩
  iexists a, cn, t, x, y
  iframe Hat
  isplitr
  · ipureintro; exact ha
  isplitr
  · ipureintro; exact hc
  iapply netConnFinalOk_plain $$ Hc

end defs

end EtcdGrove
end Perennial
