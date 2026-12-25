/-
The vocabulary of `transport`'s listeners (`client/pkg/transport/{keepalive_listener,limit_listen,timeout_listener}.go`):
the contract is `Proof/net/ListenerOk.lean`; here, the lemma about the net extension's errors their proofs take as a law,
since its proof uses the net package's results.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.PkgInit
public import Proof.net.ListenerFwd
public import Proof.net.ListenerDeadline
public import Spec.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- The error of an operation of the net extension is `nil` or an error of a connection (`resErr_netErrOrNil`,
`Proof/net/ListenerTcpLinked.lean`). -/
abbrev resErr_netErrOrNil.law : Prop :=
  ∀ (res : Option NetErr) (op : GoString) (src addr : GoInterface) (ed : Option GoInterface)
    (nm : GoString → Prop) (err : GoInterface), net.edTyped ed →
    (syscall.errnoOk (GF := GF) ∗ net.resErr res op src addr ed nm err ⊢ netErrOrNil (GF := GF) err)

/-- The error of a failed operation that has no deadline (`net.Listen`) can be read (`resErr_errReadable`, `Proof/net/ListenErrLinked.lean`). -/
abbrev resErr_errReadable.law : Prop :=
  ∀ (k : NetErr) (op : GoString) (src addr : GoInterface) (nm : GoString → Prop) (err : GoInterface),
    (syscall.errnoOk (GF := GF) ∗ net.resErr (some k) op src addr none nm err ⊢ errReadable (GF := GF) err)

variable [π : NetProtoGS]

/-- An open TCP listener, its addresses' protocols set, meets the contract (`netListenerOpenOn_lisServeFinal`,
`Proof/net/ListenerTcpLinked.lean`). -/
abbrev netListenerOpenOn_lisServeFinal.law : Prop :=
  ∀ (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF),
    netListenerOpenOn (hG := hG) l la ∗
        □ (∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → addrProto (Gg := hG.goose_globalGS) a (P a) (Q a)) ⊢
      |={⊤}=> lisServe l (tcpAcceptedFinal la P Q) ∗ lisClosable l

end laws

end EtcdGrove
end Perennial
