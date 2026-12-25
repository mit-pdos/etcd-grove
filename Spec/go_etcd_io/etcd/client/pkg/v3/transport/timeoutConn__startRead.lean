/-
`(*timeoutConn).startRead()` (`timeout_conn.go`), with a read timeout: `nil`, the wrapped connection's read deadline set, and it
may be read (`tcReady`); or an error that the `Read` returns, no byte read, and the reader's state after it.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.TimeoutDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.timeoutConn.startRead.spec : Prop :=
  ∀ (γ : transport.TcNames) (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF)
    (k : Nat) (st : RdSt) (R : List w8), 0 < sint.Z rt →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      transport.isTimeoutConn γ c ii wt rt cn P Q D S Rd ∗ transport.tcS γ rt S k ∗
      transport.tcRd γ rt Rd st R }}
    (App (Val (c @!! go.GoType.PointerType transport.timeoutConn.ty @!! go!"startRead")) (Val #()))
  {{ (err : GoInterface), RET #err;
      (⌜err = interface.nil⌝ ∗ transport.tcReady γ Rd st R) ∨
        ∃ st' : RdSt, transport.tcRd γ rt Rd st' R ∗
          ((⌜(st = .ended → st' = .ended) ∧ (st ≠ .ended → ∃ j, k ≤ j ∧ st' = .failed j)⌝ ∗ connErrOk err) ∨
            (⌜st' = .ended⌝ ∗ connEOF err)) }}

end spec

end EtcdGrove
end Perennial
