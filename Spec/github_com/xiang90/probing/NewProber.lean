/-
`probing.NewProber(rt)`: the trust boundary (`github.com/xiang90/probing` is names-only; rafthttp
stage 6c, `Transport.Start`'s probers, D39: the prober an axiom). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import GeneratedProof.github_com.xiang90.probing

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`p` is a prober `probing.NewProber` returned** (opaque, pure, so persistent; #94 N batch,
2026-12-15, `notes/specs-only/ledger.md`): the `*prober` `NewProber` allocates (`prober.go:31`), as an
interface value. Only `NewProber`'s trust-boundary spec states it (through `probing.proberOk`); what
it is for: `rafthttp.addPeerToProber`'s spec claims the prober's `AddHTTP` and `Status` (and the
returned status's methods) return only of such a prober, not of any `Prober`. -/
opaque probing.newProberRet (p : GoInterface) : Prop

/-- **A prober** (`probing.Prober`, an interface): its `RemoveAll()` returns (`Transport.Stop`'s),
and (D43 M5a, 2026-10-26, the user's decision) its `Remove(id)` returns some error
(`Transport.removePeer`'s, which ignores it). `probing.NewProber` returns one. (#94 N batch,
2026-12-15) And it is one `NewProber` returned (`probing.newProberRet`), what
`rafthttp.addPeerToProber` takes. -/
def probing.proberOk (p : GoInterface) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜p = GoInterface.ok ti⌝ ∗
    {{ True }} (App (Val #(methods ti.ty go!"RemoveAll" ti.v)) (Val #())) {{ RET #(); True }} ∗
    (∀ id : GoString, {{ True }} (App (Val #(methods ti.ty go!"Remove" ti.v)) (Val #id))
      {{ (e : GoInterface), RET #e; True }}) ∗
    ⌜probing.newProberRet p⌝)

instance probing.proberOk_persistent (p : GoInterface) : Persistent (probing.proberOk (GF := GF) p) := by
  unfold probing.proberOk; infer_instance

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`probing.NewProber(rt)`**: a prober (`probing.proberOk`), a `*prober` (`prober.go:31-39` at
probing `a49e3df8f510`: `p := &prober{...}; ...; return p`; the dynamic type pinned since
etcd-grove#94 dyn, 2026-12-15, so that `proberOk`'s `RemoveAll`/`Remove` are that type's methods). -/
abbrev probing.NewProber.spec : Prop :=
  ∀ (rt : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing }}
    (App (Val (@! _root_.Perennial.github_com.xiang90.probing.NewProber)) (Val #rt))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l);
      probing.proberOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l) }}

end spec

end EtcdGrove
end Perennial
