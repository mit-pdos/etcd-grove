/-
`timeoutConn.Read(b)` (`timeout_conn.go`): sets the read deadline, if `readTimeout` is positive, and then calls the
wrapped connection's `Read`: what that gives (`connReadOk`), or the error of `SetReadDeadline`, nothing done.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase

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
abbrev transport.timeoutConn.Read.spec : Prop :=
  ∀ (cii : GoInterfaceOk) (wt rt : w64) (Rd : List w8 → IProp GF) (R : List w8) (p : GoSlice) (xs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ connReadOk cii Rd ∗ deadlineMethodOk cii go!"SetReadDeadline" ∗
      ⌜0 < xs.length⌝ ∗ Rd R ∗ p ↦* xs }}
    (App (Val (({ Conn' := GoInterface.ok cii, writeTimeout' := wt, readTimeout' := rt } : transport.timeoutConn)
      @!! transport.timeoutConn.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
        p ↦* (ys ++ xs.drop ys.length) ∗ Rd (R ++ ys) ∗
        (⌜err = interface.nil ∧ ys ≠ []⌝ ∨ ⌜ys = []⌝ ∗ connErrOk err) }}

end spec

end EtcdGrove
end Perennial
