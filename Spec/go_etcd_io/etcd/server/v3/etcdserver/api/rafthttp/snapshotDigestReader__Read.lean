/-
`(*snapshotDigestReader).Read(p)` (`snapshot_digest.go`, etcd-io/etcd#22953; pr-nocrash/etcd-22953).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.SnapshotDigest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`d.Read(p)`** of a digest reader having read `r`, handed `F`: the next bytes `ys` of the
stream, in `Pre`, into the front of `p`; `EOF` only at a complete stream (`Φ`); `F` back. (The
stream contract `http.streamReaderOk`, of the state `digestOwn d … ∗ F`.) -/
abbrev rafthttp.snapshotDigestReader.Read.spec : Prop :=
  ∀ (d : Loc) (Src : List w8 → IProp GF) (F : IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (r : List w8) (p : GoSlice) (xs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      digestOwn d Src F Pre Φ e r ∗ F ∗ p ↦* xs ∗ http.ioEOF e }}
    (App (Val (d @!! go.GoType.PointerType rafthttp.snapshotDigestReader.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys zs : List w8, ⌜ys.length = sint.nat n ∧ zs.length = xs.length - ys.length ∧
        Pre (r ++ ys) ∧ (err = e → Φ (r ++ ys))⌝ ∗
      p ↦* (ys ++ zs) ∗ digestOwn d Src F Pre Φ e (r ++ ys) ∗ F }}

end spec

end EtcdGrove
end Perennial
