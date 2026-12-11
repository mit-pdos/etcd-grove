/- Lean-first (no Rocq counterpart).

`Codec()` (`examples/etcd/dist/leasetiming`): the machines' codec, a `remote.Codec` of seven function literals,
which computes `Do`'s service of the machines (`doCodecOk (ltSvc upd)`, `remote/DoSvc.lean`), for every slot update
`upd` (the codec does not look at it): an input `boxIn x` is `inEnc x` (every field, in order), an output `boxOut o`
`outEnc o`; `IsRead` is `Kind == KGet` (`!ltIsWrite`); `Unknown` is `Output{Unknown: true}` (`unkOutput`), `IsUnknown`
the field `Unknown`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Wire
public import GooseLang.Ext.Net.Impl
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

open Iris Iris.BI Net github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [ρ : RemoteGS]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev Codec.spec : Prop :=
  ∀ (upd : Input → (Output → IProp GF) → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec)) (Val #()))
  {{ (cd : remote.Codec), RET #cd; doCodecOk (hG := hG) (ltSvc upd) cd }}

end spec

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
end Perennial
