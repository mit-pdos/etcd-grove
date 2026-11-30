/- Lean-first (no Rocq counterpart).
`StoreCodec()` (`examples/k8s/dist/storecodec.go`): the store's codec computes `storeSvc upd`'s encodings and
decodings, which inputs are reads, the unknown outputs and which answers are unknown ones (`doCodecOk`), for
every slot update `upd` (the codec's functions do not read it).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open k8s k8s_etcd3 Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]


/-- See the file header. -/
abbrev StoreCodec.spec : Prop :=
  ∀ [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions] [RemoteGS] (upd : Input → (SOut → IProp GF) → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec)) (Val #()))
  {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd; doCodecOk (storeSvc upd) cd }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
