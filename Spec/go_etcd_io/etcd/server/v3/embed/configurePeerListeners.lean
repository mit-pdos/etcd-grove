/-
`embed.configurePeerListeners` (`server/embed/etcd.go`) of one peer URL, and the law its proof takes. Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.PeerParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.PeerSelfCert()`** with no `--peer-auto-tls`: it returns nil at once. -/
abbrev embed.Config.PeerSelfCert.law : Prop :=
  ∀ (p : Loc) (c : Config), c.PeerAutoTLS' = false →
  {{ (p ↦ c : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType Config.ty @!! go!"PeerSelfCert")) (Val #()))
  {{ RET #GoInterface.nil; p ↦ c }}

/-- **`configurePeerListeners(cfg)`** of one peer URL at the address `pa`, whose HTTP protocol is `Pp`: the listener there, to be served once by the
protocol (`embed.configurePeerListeners.law`). -/
abbrev embed.configurePeerListeners.spec : Prop :=
  ∀ (pa : GoString) (Pp : http.Proto GF),
  embed.configurePeerListeners.law (GF := GF) (hG := hG) (embed.peerAp pa Pp) (embed.peerLis pa Pp)

end spec

end EtcdGrove
end Perennial
