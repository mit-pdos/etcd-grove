module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminChain

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.apply
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

/-- One application of the selected admin method. The caller can put the
critical section and the KV resources in this linear triple. The method
receives the chain resources at the principal chosen by the auth layer. -/
def adminCall (E : AEnv GF) (c : Chain) (a : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (G : Prop)
    (sel : Option AdminReq) (need : Bool) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (log : mvcc.Log) (Pre Post : IProp GF) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
    ∀ (ar : AdminReq) (r : Loc) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
    ⌜E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧ ar.nameOk ∧ ar.gate G ∧
      ar.gate (need = true) ∧ sel = some ar ∧ ar.infoOk info⌝ -∗
    ∀ Φ : val → IProp GF,
      ar.reqIs r ∗ Own γa hs ∗ ⧗ 1 ∗ adminWTs E ∗ W ∗ applyTok E ∗
        chainRes c (.ok ai) info ∗ ar.extraPre E γa hs Pre -∗
      ▷ (∀ (resp : Loc) (err : GoInterface),
        applyTok E ∗ applyErrIs err ∗ W ∗ ar.respRo resp err ∗
        (∃ k : Prop, mPostF E c (.ok ai) log Pre Post k ∗ ar.result Own γa E.authMode hs resp err k) -∗
        Φ (PairV #resp #err)) -∗
      WP (App (Val #(methods ai.ty ar.method ai.v)) (Val (ar.arg r))) {{ Φ }})

end Perennial.EtcdGrove.apply
