/-
`pw.flush()` (pagewriter.go, private): hands the buffered bytes `pend` to the writer `wi` in one
`Write` (none if `pend` is empty) and drops the buffer whatever it returns: on success the writer has
all of `pend` and the count is `len(pend)`; on an error the writer is broken (`B out pend`, what
`io.writerStream` gives of a failed write) and the count is the writer's, any. The writer is a guarded stream (`io.writerStreamP wi ok W B`, `ok` prefix-closed): what the page writer may hand it is a prefix of `out ++ pend`, which the premise guards (the WAL's tail accepts only its intended bytes; a length bound is `io.writerStream_P`). Proved in `Proof/go_etcd_io/etcd/pkg/v3/ioutil/PageWriter__flush.lean`.
WAL W6, 2026-11-13; Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.ioutil.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.flush.spec : Prop :=
  ∀ (pw : Loc) (wi : GoInterfaceOk) (W : List w8 → IProp GF) (B : List w8 → List w8 → IProp GF)
    (ok : List w8 → Prop) (out pend : List w8),
  (∀ xs ys, xs <+: ys → ok ys → ok xs) → ok (out ++ pend) →
  ⊢ io.writerStreamP wi ok W B -∗
    {{ ioutil.ownPageWriter pw wi pend ∗ W out }}
      (App (Val (pw @!! go.GoType.PointerType go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.ty @!!
        go!"flush")) (Val #()))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ioutil.ownPageWriter pw wi [] ∗
        ((⌜err = GoInterface.nil ∧ sint.Z n = pend.length⌝ ∗ W (out ++ pend)) ∨
         (⌜err ≠ GoInterface.nil⌝ ∗ errReadable err ∗ B out pend)) }}

/-- `spec` over a writer called only with bytes (`io.writerStreamPNE`): `flush` writes only a non-empty buffer (unit `noioerr`). -/
abbrev go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.flush.specNE : Prop :=
  ∀ (pw : Loc) (wi : GoInterfaceOk) (W : List w8 → IProp GF) (B : List w8 → List w8 → IProp GF)
    (ok : List w8 → Prop) (out pend : List w8),
  (∀ xs ys, xs <+: ys → ok ys → ok xs) → ok (out ++ pend) →
  ⊢ io.writerStreamPNE wi ok W B -∗
    {{ ioutil.ownPageWriter pw wi pend ∗ W out }}
      (App (Val (pw @!! go.GoType.PointerType go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.ty @!!
        go!"flush")) (Val #()))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ioutil.ownPageWriter pw wi [] ∗
        ((⌜err = GoInterface.nil ∧ sint.Z n = pend.length⌝ ∗ W (out ++ pend)) ∨
         (⌜err ≠ GoInterface.nil⌝ ∗ errReadable err ∗ B out pend)) }}

end spec

end EtcdGrove
end Perennial
