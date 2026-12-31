/-
`exactReadCloser.Read` (`readcloser.go`; 2026-12-28). Lean-first (no Rocq counterpart).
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

/-- `e.Read(p)` of an exact-size reader of `size` bytes, at the bytes `r` read so far: `e.rc`'s read, its
bytes counted. `rc` never delivers more than `size` bytes, so `ErrExpectEOF` is not returned. A call
of `rc` that delivers nothing before `size` bytes gives `ErrShortRead` in place of `rc`'s error, so
`io.EOF` comes only at the end, where the bytes satisfy `image`. Go's `nil` with no byte (an empty `p`)
becomes `ErrShortRead` too. -/
abbrev ioutil.exactReadCloser.Read.spec : Prop :=
  ∀ (l : Loc) (ri : GoInterfaceOk) (total : w64) (γ : GName) (size : Nat) (image : List w8 → Prop)
    (S : List w8 → IProp GF) (e : GoInterface) (r : List w8) (p : GoSlice) (xs : List w8),
  sint.Z total = size →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil ∗ ioutil.isExact l ri total γ ∗
      io.exactStream ri S http.errStrOk ∗
      □ (∀ r, S r -∗ ⌜r.length ≤ size ∧ (size ≤ r.length → image r)⌝) ∗
      globalAddr _root_.Perennial.io.EOF ↦□ e ∗ ioutil.exactCount γ r ∗ S r ∗ p ↦* xs }}
    (App (Val (l @!! go.GoType.PointerType ioutil.exactReadCloser.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧ (err = e → image (r ++ ys))⌝ ∗
        io.errAt (fun _ => http.errStrOk) (r ++ ys) err ∗
        p ↦* (ys ++ xs.drop ys.length) ∗ ioutil.exactCount γ (r ++ ys) ∗ S (r ++ ys) }}

end spec

end EtcdGrove
end Perennial
