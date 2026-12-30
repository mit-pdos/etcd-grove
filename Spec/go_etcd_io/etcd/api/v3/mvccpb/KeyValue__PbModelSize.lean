/-
`(*mvccpb.KeyValue).PbModelSize(cached)` (#37 S4.1): as `PutRequest`'s frozen spec
(`PutRequest__PbModelSize.lean`), on a frozen `KeyValue` (`kvRoC`), with the witness `kvFresh`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev mvccpb.KeyValue.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : KvC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ kvRoC (GF := GF) l c ∗
      (if fr then kvFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.KeyValue.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → kvSize c < 2 ^ 63 →
        sint.Z n = kvSize c⌝ ∗
      (⌜cached = false ∧ kvSize c < 2 ^ 63⌝ -∗ kvFresh l c) }}

/-- **On an owned message** (`kvOwnAt`, its size cache `sc`): uncached, or cached with the size stored, the size for
a content below `2^63`, the cache then the size's; the message, its slices the caller's, otherwise unchanged. -/
abbrev mvccpb.KeyValue.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (q : KvOwnSl) (c : KvC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (kvSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ kvOwnAt (GF := GF) l q c sc }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.KeyValue.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, kvOwnAt l q c sc' ∗
      ⌜kvSize c < 2 ^ 63 → sint.Z n = kvSize c ∧ sc' = cacheStore (kvSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
