/-
`(*client.ClientBatch).PbModelSize(cached)` (#37 S5, pb37-h-cb) on a frozen batch (`cbRoC`): uncached, the size
(`cbSize`), each message's by its own `PbModelSize` (uncached too), the cache stored, and the batch fresh for
good (`cbFresh`: its own flag and its messages'); cached, **only under the witness** (`cached = true → fr =
true`: a cached recompute adds the messages' cached sizes, so without their witnesses it could store a
stale-derived size into a flagged cache; the restriction of walpb's `Snapshot`, `notes/decisions.md`). The
size is claimed only below `2^63`. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.proto.client.PbClientBatch
public import Net.Proof.models_lab.pbcodec.SliceKeep

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Perennial.raxos.msg Perennial.EtcdGrove

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

/-- See the file header. -/
abbrev raxos.proto.client.ClientBatch.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : CbC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ cbRoC (GF := GF) l c ∗
      (if fr then cbFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.proto.client.ClientBatch.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜cbSize c < 2 ^ 63 → sint.Z n = cbSize c⌝ ∗
      (⌜cached = false ∧ cbSize c < 2 ^ 63⌝ -∗ cbFresh l c) }}

end spec

end Perennial
