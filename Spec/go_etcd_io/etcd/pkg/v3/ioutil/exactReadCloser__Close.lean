/-
`exactReadCloser.Close` (`readcloser.go`; 2026-12-28). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.ioutil.ExactDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- `e.Close()`, from any goroutine, any number of times, maybe during a `Read`: it closes `rc`, whose
`Close` returns `nil`, and returns `ErrShortRead` if fewer than `total` bytes were read, else `nil`. -/
abbrev ioutil.exactReadCloser.Close.spec : Prop :=
  ∀ (l : Loc) (ri : GoInterfaceOk) (total : w64) (γ : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil ∗ ioutil.isExact l ri total γ ∗
      io.rcCloseOk (GoInterface.ok ri) }}
    (App (Val (l @!! go.GoType.PointerType ioutil.exactReadCloser.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; ioutil.exactCloseErr err }}

end spec

end EtcdGrove
end Perennial
