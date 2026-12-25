/-
`embed.newServeCtx` (`server/embed/serve.go:102`). (p2-su-start, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- What `newServeCtx` fills in. -/
def embed.newCtxOf (lg : Loc) (ctx : GoInterface) (cancel : GoFunc) (mh : Loc) (ch : GoChan) : serveCtx :=
  { (zeroValDef : serveCtx) with lg' := lg, ctx' := ctx, cancel' := cancel, userHandlers' := mh, serversC' := ch }

/-- **`newServeCtx(lg)`**: a new serving context, with no listener and no address: a context that ends when `cancel` is called, an empty map of the
user's handlers, and `serversC`, empty with room for two. -/
abbrev embed.newServeCtx.spec : Prop :=
  ∀ lg : Loc,
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ zapLoggerOk lg }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.newServeCtx)) (Val #lg))
  {{ (sc : Loc) (ctx : GoInterfaceOk) (γx : context.ContextNames) (cancel : GoFunc) (mh : Loc) (ch : GoChan) (γ : ChanNames), RET #sc;
      sc ↦ embed.newCtxOf lg (GoInterface.ok ctx) cancel mh ch ∗
      context.isContext ctx { Values := ∅, Deadline := none, Done_gn := γx, PDone := iprop(True) } ∗ embed.cancelOk cancel ∗
      mh ↦$ (∅ : GMap GoString GoInterface) ∗ isChan ch γ Loc ∗ ⌜γ.chanCap = W64 2⌝ ∗ ownChan γ Loc (.Buffered []) }}

end spec

end EtcdGrove
end Perennial
