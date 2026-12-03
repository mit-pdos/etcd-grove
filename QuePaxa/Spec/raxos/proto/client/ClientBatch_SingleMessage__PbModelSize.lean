/-
`(*client.ClientBatch_SingleMessage).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S5, pb37-h-cb) on a frozen message (`cbSingleRoC`): uncached, it returns the size (`cbSingleSize`, the
length of its encoding) and stores the cache (size + 1, or 0 past `MaxInt32 - 1`) atomically, which makes the
message fresh for good (`cbSingleFresh`); cached, **only under the witness** (`cached = true → fr = true`: the
cache, if above 0, less one, else recomputed). The size is claimed only below `2^63` (Go's `int` additions
wrap). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.proto.client.PbClientBatch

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
abbrev raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.spec : Prop :=
  ∀ (p : Loc) (s : CbSingleC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ cbSingleRoC (GF := GF) p s ∗
      (if fr then cbSingleFresh p s else True) }}
    (App (Val (p @!! go.GoType.PointerType raxos.proto.client.ClientBatch_SingleMessage.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜cbSingleSize s < 2 ^ 63 → sint.Z n = cbSingleSize s⌝ ∗
      (⌜cached = false ∧ cbSingleSize s < 2 ^ 63⌝ -∗ cbSingleFresh p s) }}

end spec

end Perennial
