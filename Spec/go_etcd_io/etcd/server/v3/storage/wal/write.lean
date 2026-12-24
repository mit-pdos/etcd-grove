/-
`write(w, uint64buf, data, lenField)` (`server/storage/wal/encoder.go:124-140`), at the encoder's
writer, a `*ioutil.PageWriter` (`ioutil.ownPageWriter`) over a stream writer `wi`
(`io.writerStreamP wi ok W B`, guarded: `ok`, prefix-closed, holds of everything written): puts the length word in `uint64buf` (`binary.LittleEndian.PutUint64`),
writes it, then `data`, through the page writer (the metrics in between have no effect the model
sees). On success the page writer has accepted `u64Le lenField ++ data` after its pending bytes; on
an error (the first write's, or the second's) its buffer is dropped and the writer is broken by one
of its `Write`s, `B (out ++ a) b`, `a ++ b` a prefix of pending ++ the frame. Premise: `len(data) < 2^62` (`PageWriter.Write`'s). Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/write.lean`. W6; Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.EncDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.write.spec : Prop :=
  ∀ (pw : Loc) (wi : GoInterfaceOk) (W : List w8 → IProp GF) (B : List w8 → List w8 → IProp GF)
    (ok : List w8 → Prop) (out pend : List w8) (u : GoSlice) (us : List w8) (d : GoSlice) (ds : List w8) (dq : DFrac) (lenField : w64),
  us.length = 8 → ds.length < 2 ^ 62 → (∀ xs ys, xs <+: ys → ok ys → ok xs) →
  ok (out ++ pend ++ u64Le lenField ++ ds) →
  ⊢ io.writerStreamP wi ok W B -∗
    {{ encEnv ∗ ioutil.ownPageWriter pw wi pend ∗ W out ∗ u ↦* us ∗ d ↦*{dq} ds }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.write))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.ty)
          #pw))) (Val #u)) (Val #d)) (Val #lenField))
    {{ (err : GoInterface), RET #err;
        ∃ pend' : List w8, ioutil.ownPageWriter pw wi pend' ∗ u ↦* u64Le lenField ∗ d ↦*{dq} ds ∗
          ((∃ ys : List w8, ⌜err = GoInterface.nil ∧ ys ++ pend' = pend ++ u64Le lenField ++ ds⌝ ∗
              W (out ++ ys)) ∨
           (∃ a b : List w8, ⌜err ≠ GoInterface.nil ∧ pend' = [] ∧
              a ++ b <+: pend ++ u64Le lenField ++ ds⌝ ∗ errReadable err ∗ B (out ++ a) b)) }}

/-- `spec` over a writer called only with bytes (`io.writerStreamPNE`, unit `noioerr`). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.write.specNE : Prop :=
  ∀ (pw : Loc) (wi : GoInterfaceOk) (W : List w8 → IProp GF) (B : List w8 → List w8 → IProp GF)
    (ok : List w8 → Prop) (out pend : List w8) (u : GoSlice) (us : List w8) (d : GoSlice) (ds : List w8) (dq : DFrac) (lenField : w64),
  us.length = 8 → ds.length < 2 ^ 62 → (∀ xs ys, xs <+: ys → ok ys → ok xs) →
  ok (out ++ pend ++ u64Le lenField ++ ds) →
  ⊢ io.writerStreamPNE wi ok W B -∗
    {{ encEnv ∗ ioutil.ownPageWriter pw wi pend ∗ W out ∗ u ↦* us ∗ d ↦*{dq} ds }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.write))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.ioutil.PageWriter.ty)
          #pw))) (Val #u)) (Val #d)) (Val #lenField))
    {{ (err : GoInterface), RET #err;
        ∃ pend' : List w8, ioutil.ownPageWriter pw wi pend' ∗ u ↦* u64Le lenField ∗ d ↦*{dq} ds ∗
          ((∃ ys : List w8, ⌜err = GoInterface.nil ∧ ys ++ pend' = pend ++ u64Le lenField ++ ds⌝ ∗
              W (out ++ ys)) ∨
           (∃ a b : List w8, ⌜err ≠ GoInterface.nil ∧ pend' = [] ∧
              a ++ b <+: pend ++ u64Le lenField ++ ds⌝ ∗ errReadable err ∗ B (out ++ a) b)) }}

end spec

end EtcdGrove
end Perennial
