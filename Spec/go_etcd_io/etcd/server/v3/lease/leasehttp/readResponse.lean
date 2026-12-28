/-
`leasehttp.readResponse(resp)` (`server/lease/leasehttp/http.go`; ttlhttp T3, 2026-12-05): the reply of
`TimeToLiveHTTP` and `RenewHTTP`, read whole up to `maxLeaseHTTPResponseSize`. Lean-first.
-/
module

public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Base
public import Spec.fmt.ErrorfPlain
public import Proof.errors.NewVarCell

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `maxLeaseHTTPResponseSize` (`http.go`: `100 * 1024 * 1024`). -/
abbrev leasehttp.maxRespSize : Nat := 104857600

/-- **`readResponse(resp)`** of a response received for `R` (`respAt`), its body read from the start
(`respReader … []`), `R` neither `HEAD` nor `CONNECT` (`respRead_spec`'s `io.EOF` clause): it reads
the body through `io.LimitReader(resp.Body, max+1)` and closes it. Either `nil` and the whole body
`bs`, at most `maxLeaseHTTPResponseSize` bytes, which the handler wrote at `R`'s status
(`□ resp R γk st bs`: the read ended at `io.EOF` short of the limit); or an error, the body read's
(`errStrOk`, and `readErrOf rd`: `io.ReadAll`'s, unwrapped, a `Read`'s of the body) or `readResponse`'s own for a longer body (`fmt.Errorf` of a
format without `%w`: an `*errors.errorString` of its message). -/
abbrev leasehttp.readResponse.spec : Prop :=
  ∀ (H : http.HttpNet GF) (resp : Loc) (st : w64) (rd : GoInterface)
    (Hd : List (GoString × GoString) → Prop) (R : http.HReq) (γk : GName),
  R.meth ≠ go!"HEAD" → R.meth ≠ go!"CONNECT" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp ∗
      http.respAt resp st rd Hd ∗ http.respReader H rd R γk st [] ∗ http.respCloser rd }}
    (App (Val (@! go_etcd_io.etcd.server.v3.lease.leasehttp.readResponse)) (Val #resp))
  {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ bs : List w8, b ↦* bs ∗ ⌜bs.length ≤ leasehttp.maxRespSize⌝ ∗
          □ (H.proto R.host).resp R γk st bs) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err ∗ http.readErrOf rd err) ∨
      (∃ (x : Loc) (msg : GoString),
        ⌜err = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∧
          fmt.litPrefix go!"lease: response body exceeds %d bytes limit" <+: msg⌝ ∗
        errStrCell x msg ∗
        □ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
          WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
            go!"Error" #x)) (Val #())) {{ Φ }}) }}

end spec

end EtcdGrove
end Perennial
