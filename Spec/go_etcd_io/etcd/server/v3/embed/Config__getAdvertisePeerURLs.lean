/-
`(*embed.Config).getAdvertisePeerURLs()` (`server/embed/config.go:1333`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__getAdvertisePeerURLs.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.getAdvertisePeerURLs()`**: a new slice of the URLs' strings: `http://host` of a plain one. -/
abbrev embed.Config.getAdvertisePeerURLs.spec : Prop :=
  ∀ (p : Loc) (dq dqu : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (us : List _root_.Perennial.net.url.URL),
  {{ (p ↦{dq} c ∗ c.AdvertisePeerUrls' ↦*{dqu} us : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"getAdvertisePeerURLs")) (Val #()))
  {{ (out : GoSlice) (ss : List GoString), RET #out; p ↦{dq} c ∗ c.AdvertisePeerUrls' ↦*{dqu} us ∗ out ↦* ss ∗
      ⌜ss.length = us.length ∧
        ∀ (j : Nat) (u : _root_.Perennial.net.url.URL), us[j]? = some u → http.urlRootPlain u →
          ss[j]? = some (embed.urlStr u)⌝ }}

end spec

end EtcdGrove
end Perennial
