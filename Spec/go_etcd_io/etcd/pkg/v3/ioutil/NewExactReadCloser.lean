/-
`NewExactReadCloser` (`readcloser.go`; 2026-12-28). Lean-first (no Rocq counterpart).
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

/-- `NewExactReadCloser(rc, totalBytes)` of a reader `rc` that delivers at most `totalBytes` bytes
(`io.exactReader`) and whose `Close` returns: a reader whose complete streams are the whole
`totalBytes` bytes, so in `image` (`io.streams`): an early `io.EOF` of `rc` is an error of it. Its
`Close` returns, from any goroutine, also during a `Read` (`net/http` closes a request's body so). -/
abbrev ioutil.NewExactReadCloser.spec : Prop :=
  ∀ (rc : GoInterface) (total : w64) (size : Nat) (image : List w8 → Prop), sint.Z total = size →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil ∗
      io.exactReader rc size image ∗ io.rcCloseOk rc }}
    (App (App (Val (@! go_etcd_io.etcd.pkg.v3.ioutil.NewExactReadCloser)) (Val #rc)) (Val #total))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType ioutil.exactReadCloser.ty) #l);
      io.streams (interface.mkOk (go.GoType.PointerType ioutil.exactReadCloser.ty) #l) image
        http.errStrOk ∗
      □ {{ (True : IProp GF) }}
          (App (Val #(methods (go.GoType.PointerType ioutil.exactReadCloser.ty) go!"Close" #l)) (Val #()))
        {{ (err : GoInterface), RET #err; ioutil.exactCloseErr err }} }}

end spec

end EtcdGrove
end Perennial
